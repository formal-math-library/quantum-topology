/-
The map on homology of a cobordism with dots.
-/
import Canon.FurtherTheorems.DottedFoams.DotSection

/-!
# The map on homology of a cobordism with dots

A cobordism with dots has at most one map on homology, and exactly one if its map of chains commutes
with the differentials.  It is zero if no instanton has as many dimensions as there are dots.

## Main results

* `FurtherTheorems.DottedFoams.DotCut.InducesMap.eq`: uniqueness.
* `FurtherTheorems.DottedFoams.DotCut.existsUnique_inducesMap`: existence.
* `FurtherTheorems.DottedFoams.DotCut.inducesMap_iff_of_comm`: its values on classes of cycles.
* `FurtherTheorems.DottedFoams.DotCut.inducesMap_iff_eq_zero`: without counted instantons it is zero.
-/

open InstantonWeb

noncomputable section

namespace FurtherTheorems.DottedFoams.DotCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type} [Finite ι] {δ : ι → ℝ × M}
  {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {D : DotCut X δ} {f f' : a.homology →ₗ[ZMod 2] b.homology}

/-- A cobordism with dots has at most one map on homology. -/
theorem InducesMap.eq (hf : D.InducesMap f) (hf' : D.InducesMap f') : f = f' :=
  LinearMap.ext fun x => ((hf' x (f x)).2 ((hf x (f x)).1 rfl)).symm

/-- **Values of the map on homology.**  If the map of chains is a chain map, the map on homology is
the linear map that takes the class of each cycle to the class of its image. -/
theorem inducesMap_iff_of_comm (h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap) :
    D.InducesMap f ↔ ∀ (z : a.cycles) (z' : b.cycles), D.chainMap z = z' →
      f (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  refine ⟨fun hf z z' hz => (hf _ _).2 ⟨z, z', hz, rfl, rfl⟩, fun hf x y => ⟨?_, ?_⟩⟩
  · rintro rfl
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      have hz : D.chainMap z ∈ b.cycles :=
        (LinearMap.congr_fun h z.1).symm.trans (by simp [show a.differential z = 0 from z.2])
      exact ⟨z, ⟨_, hz⟩, rfl, rfl, (hf z ⟨_, hz⟩ rfl).symm⟩
  · rintro ⟨z, z', hz, rfl, rfl⟩
    exact hf z z' hz

/-- **Existence of the map on homology.**  A map of chains that commutes with the differentials has
exactly one map on homology. -/
theorem existsUnique_inducesMap
    (h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap) : ∃! f, D.InducesMap f := by
  have hc : ∀ z ∈ a.cycles, D.chainMap z ∈ b.cycles := fun z hz =>
    (LinearMap.congr_fun h z).symm.trans (by simp [show a.differential z = 0 from hz])
  have hb : a.boundaries ≤ b.boundaries.comap (D.chainMap.restrict hc) := fun _ ⟨u, hu⟩ =>
    ⟨D.chainMap u, (LinearMap.congr_fun h u).symm.trans (congrArg D.chainMap hu)⟩
  refine ⟨Submodule.mapQ _ _ _ hb, (inducesMap_iff_of_comm h).2 fun z z' hz => ?_,
    fun f hf => hf.eq ((inducesMap_iff_of_comm h).2 fun z z' hz => ?_)⟩ <;>
  exact congrArg Submodule.Quotient.mk (Subtype.ext hz)

/-- If no instanton has the number of dots as its index, the map of chains is zero. -/
theorem chainMap_eq_zero (h : ∀ T, X.IsInstanton T → ¬ X.HasIndex T (Nat.card ι)) :
    D.chainMap = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have (y : b.CriticalClass) : IsEmpty (D.CutModuliSpace x y) :=
    ⟨fun p => Quot.inductionOn p fun ⟨T, hT, h', _⟩ => h T hT h'⟩
  simp [chainMap, Finsupp.linearCombination_single]

/-- If no instanton has the number of dots as its index, the map on homology is zero. -/
theorem inducesMap_iff_eq_zero (h : ∀ T, X.IsInstanton T → ¬ X.HasIndex T (Nat.card ι)) :
    D.InducesMap f ↔ f = 0 := by
  have h0 : D.InducesMap 0 :=
    (inducesMap_iff_of_comm (by simp [chainMap_eq_zero h])).2 fun z z' hz =>
      ((Submodule.Quotient.mk_eq_zero b.boundaries).2
        ⟨0, by simpa [chainMap_eq_zero h] using hz⟩).symm
  exact ⟨fun hf => hf.eq h0, fun hf => hf ▸ h0⟩

end FurtherTheorems.DottedFoams.DotCut
