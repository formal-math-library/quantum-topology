/-
Composition, sums and homotopy invariance of the maps induced on collapsed homology.
-/
import Canon.Lemmas.Grid.Torsion.Collapse

/-!
# Induced maps of collapsed homology

The maps induced on the collapsed homology by maps of the free modules compose and add, and
homotopic maps of the free modules induce one map.

## Main results

* `Grid.Diagram.IsInduced.comp`, `Grid.Diagram.IsInduced.add`, `Grid.Diagram.isInduced_id`,
  `Grid.Diagram.isInduced_zero`.
* `Grid.Diagram.IsInduced.eq_of_homotopic`: homotopic maps induce equal maps.
* `Grid.Diagram.isInduced_collapsedVar`: the common variable is induced by the variable of the
  first marked column.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' n'' l l' l'' : ℕ} {G : Diagram n} {m : Fin (l + 1) → Fin n} {G' : Diagram n'}
  {m' : Fin (l' + 1) → Fin n'} {G'' : Diagram n''} {m'' : Fin (l'' + 1) → Fin n''}

/-- The identity induces the identity. -/
theorem isInduced_id : IsInduced G m G m LinearMap.id LinearMap.id :=
  fun _ hz => ⟨hz, rfl⟩

/-- The zero map induces zero. -/
theorem isInduced_zero : IsInduced G m G' m' 0 0 := fun z hz => by
  refine ⟨by simp, ?_⟩
  simp only [LinearMap.zero_apply]
  rfl

/-- Induced maps compose. -/
theorem IsInduced.comp {φ : Gens n →ₗ[ZMod 2] Gens n'} {ψ : Gens n' →ₗ[ZMod 2] Gens n''}
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    {F' : G'.collapsedHomology m' →ₗ[ZMod 2] G''.collapsedHomology m''}
    (h' : IsInduced G' m' G'' m'' ψ F') (h : IsInduced G m G' m' φ F) :
    IsInduced G m G'' m'' (ψ ∘ₗ φ) (F' ∘ₗ F) := fun z hz => by
  obtain ⟨hφz, hF⟩ := h z hz
  obtain ⟨hψz, hF'⟩ := h' (φ z) hφz
  exact ⟨hψz, by rw [LinearMap.comp_apply, hF, hF']; rfl⟩

/-- Induced maps add. -/
theorem IsInduced.add {φ ψ : Gens n →ₗ[ZMod 2] Gens n'}
    {F F' : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (h : IsInduced G m G' m' φ F) (h' : IsInduced G m G' m' ψ F') :
    IsInduced G m G' m' (φ + ψ) (F + F') := fun z hz => by
  obtain ⟨hφz, hF⟩ := h z hz
  obtain ⟨hψz, hF'⟩ := h' z hz
  refine ⟨by rw [LinearMap.add_apply, Submodule.Quotient.mk_add, map_add, hφz, hψz, add_zero], ?_⟩
  rw [LinearMap.add_apply, hF, hF', ← Submodule.Quotient.mk_add]
  rfl

/-- Induced maps scale. -/
theorem IsInduced.smul {φ : Gens n →ₗ[ZMod 2] Gens n'}
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'} (a : ZMod 2)
    (h : IsInduced G m G' m' φ F) : IsInduced G m G' m' (a • φ) (a • F) := fun z hz => by
  obtain ⟨hφz, hF⟩ := h z hz
  refine ⟨by rw [LinearMap.smul_apply, Submodule.Quotient.mk_smul, map_smul, hφz, smul_zero], ?_⟩
  rw [LinearMap.smul_apply, hF, ← Submodule.Quotient.mk_smul]
  rfl

/-- Induced maps add up over finite sets. -/
theorem isInduced_sum {ι : Type*} (s : Finset ι) {φ : ι → Gens n →ₗ[ZMod 2] Gens n'}
    {F : ι → G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (h : ∀ i ∈ s, IsInduced G m G' m' (φ i) (F i)) :
    IsInduced G m G' m' (∑ i ∈ s, φ i) (∑ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isInduced_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- **Homotopic maps induce one map.**  Two maps of the free modules whose difference is
`H d + d H` up to the relations, where `H` carries relations to relations, induce the same map
of the homologies. -/
theorem IsInduced.eq_of_homotopic {φ ψ H : Gens n →ₗ[ZMod 2] Gens n'}
    {F F' : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (h : IsInduced G m G' m' φ F) (h' : IsInduced G m G' m' ψ F')
    (hH : collapseRel m ≤ (collapseRel m').comap H)
    (hd : ∀ z, φ z - ψ z - (H (G.countOp (ZMod 2) ∅ 0 z) + G'.countOp (ZMod 2) ∅ 0 (H z)) ∈
      collapseRel m') :
    F = F' := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨hφz, hF⟩ := h z hx
      obtain ⟨hψz, hF'⟩ := h' z hx
      rw [hF, hF']
      refine (Submodule.Quotient.eq _).2 ⟨Submodule.Quotient.mk (H z), ?_⟩
      have hdz : G.countOp (ZMod 2) ∅ 0 z ∈ collapseRel m :=
        (Submodule.Quotient.mk_eq_zero _).1 hx
      have h1 := add_mem (hd z) (Submodule.mem_comap.1 (hH hdz))
      show Submodule.Quotient.mk (G'.countOp (ZMod 2) ∅ 0 (H z)) =
        (Submodule.Quotient.mk (φ z) : Gens n' ⧸ collapseRel m') - Submodule.Quotient.mk (ψ z)
      rw [← Submodule.Quotient.mk_sub, eq_comm, Submodule.Quotient.eq]
      convert h1 using 1
      abel

/-- One map of the free modules induces at most one map. -/
theorem IsInduced.unique {φ : Gens n →ₗ[ZMod 2] Gens n'}
    {F F' : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (h : IsInduced G m G' m' φ F) (h' : IsInduced G m G' m' φ F') : F = F' :=
  h.eq_of_homotopic h' (H := 0) (by simp) fun z => by simp

/-- The common variable is induced by the variable of the first marked column. -/
theorem isInduced_collapsedVar (G : Diagram n) (m : Fin (l + 1) → Fin n) :
    IsInduced G m G m (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0)) (G.collapsedVar m) := by
  unfold collapsedVar
  exact Exists.choose_spec (p := fun F => IsInduced G m G m _ F) _

end Diagram

end Grid
