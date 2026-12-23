/-
The charts of the graphs are open in the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartBranch
import Canon.Lemmas.GromovWitten.VirtualClass.ChartFibres
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMapExists
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMapLimit
import Canon.Lemmas.GromovWitten.VirtualClass.CompactSpace
import Canon.Lemmas.GromovWitten.VirtualClass.GraphProper
import Canon.Lemmas.GromovWitten.VirtualClass.GraphSymmetry
import Canon.Lemmas.GromovWitten.VirtualClass.ProperCover
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLaws

/-!
# The charts are open

The stable maps in the chart of a graph are open in the space of stable maps, and their topology is
that of a quotient of the chart.

## Main results

* `GromovWitten.FixedMaps.IsRenumbering.exists_isChartMap`: new numbers of the vertices and edges do
  not change the stable maps in the chart.
* `GromovWitten.FixedMaps.isOpenEmbedding_of_isChartMap`
-/

open Function Set Topology StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open Canon.Models.RiemannSphereOnePoint
open scoped OnePoint Nat

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} {Γ Γ' : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The stable maps of a point are isomorphic. -/
theorem IsChartMap.equiv {y : GraphChart Γ hd} {f f' : StableMap g 0 d} (h : IsChartMap y f)
    (h' : IsChartMap y f') : f ≈ f' :=
  (h.equiv_iff h').2 ⟨1, .one, 1, fun _ => one_pow _, GraphChart.IsCarried.one y⟩

/-- **The stable maps in the chart** do not depend on the numbers of the vertices and edges. -/
theorem IsRenumbering.exists_isChartMap {ρ : Renumbering a b e}
    (hρ : IsRenumbering ρ Γ ![] Γ' ![]) {y : GraphChart Γ hd} {f : StableMap g 0 d}
    (h : IsChartMap y f) : ∃ (y' : GraphChart Γ' hd) (f' : _), IsChartMap y' f' ∧ f ≈ f' := by
  have hX {Γ : FixedGraph g d 0 a b e} v : (graphModel Γ hd v).IsComplete :=
    isComplete_graphModel hd
  obtain ⟨H, hH⟩ := exists_isCarried hρ hX hX (ζ := 1) fun _ => one_pow _
  obtain ⟨f', h'⟩ := FixedMaps.exists_isChartMap (H y)
  exact ⟨H y, f', h', (h.equiv_iff h').2 ⟨ρ, hρ, 1, fun _ => one_pow _, hH y⟩⟩

/-- Graphs with one stable map in common have the same stable maps. -/
theorem IsChartMap.exists_isChartMap {a' b' e' : ℕ} {Γ' : FixedGraph g d 0 a' b' e'}
    {y : GraphChart Γ hd} {y' : GraphChart Γ' hd} {f f' : StableMap g 0 d} (h : IsChartMap y f)
    (h' : IsChartMap y' f') (hf : f ≈ f') {z : GraphChart Γ hd} {F : StableMap g 0 d}
    (hz : IsChartMap z F) : ∃ (z' : GraphChart Γ' hd) (F' : _), IsChartMap z' F' ∧ F ≈ F' := by
  obtain ⟨rfl, rfl, rfl⟩ := h.eq_of_equiv h' hf
  obtain ⟨ρ, hρ, -⟩ := (h.equiv_iff h').1 hf
  exact hρ.exists_isChartMap hz

/-- Every vertex of a graph has a cover. -/
theorem exists_slotVertex (hd : 0 < d) (v : Fin a ⊕ Fin b) :
    ∃ s, slotVertex Γ ![] (.inl s) = v := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (length_slots_pos (Γ := Γ) (v := v) hd)
  rcases x with s | y
  exacts [⟨s, mem_slots.1 hx⟩, y.elim0]

/-- **The charts of the graphs are open.**  The stable maps in the chart of a graph are open in the
space of stable maps, and this part is the quotient of the chart in which the points with isomorphic
maps are equal. -/
theorem isOpenEmbedding_of_isChartMap {G : GraphChart Γ hd → StableMap.Moduli g 0 d}
    (hG : ∀ {y f}, IsChartMap y f → G y = f.toModuli) {Q : Type*} [TopologicalSpace Q]
    {π : GraphChart Γ hd → Q} (hπ : IsQuotientMap π) {F : Q → StableMap.Moduli g 0 d}
    (hF : Injective F) (hFG : F ∘ π = G) : IsOpenEmbedding F := by
  choose f hf using fun (i : NumberedGraph g 0 0 d) (y : GraphChart i.graph hd) =>
    FixedMaps.exists_isChartMap y
  let i₀ : NumberedGraph g 0 0 d := ⟨Γ, ![], fun v _ => exists_slotVertex hd v⟩
  have := StableMap.t2Space_stableMaps (g := g) (n := 0) hd
  have := StableMap.compactSpace_stableMaps (g := g) (n := 0) hd
  have hbr (i : NumberedGraph g 0 0 d) (y : GraphChart i.graph hd) (q : OnePoint ℂ) :
      q ∈ (f i y).toModuli.branchPoints ↔
        (∃ v, ∃ b ∈ (graphModel i.graph hd (.inl v)).branch (y.1 (.inl v)), (b : OnePoint ℂ) = q) ∨
          ∃ v, ∃ b ∈ (graphModel i.graph hd (.inr v)).branch (y.1 (.inr v)), sphereInv b = q := by
    change q ∈ branchPoints (f i y).curve (f i y).toFun ↔ _
    rw [(hf i y).branchPoints_eq]
    simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_sum, Finset.mem_univ, true_and]
    exact or_congr ⟨fun ⟨b, ⟨v, hb⟩, h⟩ => ⟨v, b, hb, h⟩, fun ⟨v, b, hb, h⟩ => ⟨b, ⟨v, hb⟩, h⟩⟩
      ⟨fun ⟨b, ⟨v, hb⟩, h⟩ => ⟨v, b, hb, h⟩, fun ⟨v, b, hb, h⟩ => ⟨b, ⟨v, hb⟩, h⟩⟩
  refine isOpenEmbedding_of_isCompact_preimage
    (U := {m | ∀ z ∈ Metric.sphere (0 : ℂ) 1, (z : OnePoint ℂ) ∉ m.branchPoints})
    (G := fun i y => (f i y).toModuli) (i := i₀) ?_ (fun i => ?_) (fun i K hKU hK => ?_) ?_ ?_ hπ hF
      (hFG.trans (funext fun y => hG (hf i₀ y)))
  · exact StableMap.Moduli.isOpen_setOf_forall_notMem_branchPoints hd (isCompact_sphere 0 1)
  · exact continuous_toModuli_of_isChartMap (hf i)
  · exact VertexChart.isCompact_preimage d.factorial_pos
      (fun v => (graphModel i.graph hd v).toVertexChart) hd
      (continuous_toModuli_of_isChartMap (hf i))
      (fun y v b hb => (hbr i y b).2 (.inl ⟨v, b, hb, rfl⟩))
      (fun y v b hb => (hbr i y _).2 (.inr ⟨v, b, hb, rfl⟩)) hK fun m hm z hz =>
        hKU hm z (mem_sphere_zero_iff_norm.2 hz)
  · refine Subset.antisymm (iUnion_subset fun i => range_subset_iff.2 fun y z hz hzy => ?_)
      fun m hm => ?_
    · rw [mem_sphere_zero_iff_norm] at hz
      rcases (hbr i y z).1 hzy with ⟨v, b, hb, h⟩ | ⟨v, b, hb, h⟩
      · rw [OnePoint.coe_eq_coe] at h
        exact ((y.2 _).2 b hb).ne (h ▸ hz)
      · have hb1 := (y.2 _).2 b hb
        rcases eq_or_ne b 0 with rfl | hb0
        · simp at h
        · rw [sphereInv_coe_of_ne hb0, OnePoint.coe_eq_coe] at h
          rw [← h, norm_inv, inv_eq_one] at hz
          exact hb1.ne hz
    · obtain ⟨f', rfl⟩ := Quotient.exists_rep m
      obtain ⟨a, b, e, Γ, y, h⟩ := exists_isChartMap_of_notMem hd (f := f') fun z hz =>
        hm z (mem_sphere_zero_iff_norm.2 hz)
      let i : NumberedGraph g 0 0 d := ⟨Γ, ![], fun v _ => exists_slotVertex hd v⟩
      exact mem_iUnion.2 ⟨i, y, StableMap.toModuli_eq_iff.2 ((hf i y).equiv h)⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    have key {i j : NumberedGraph g 0 0 d} {y : GraphChart i.graph hd} {y' : GraphChart j.graph hd}
        (h : f i y ≈ f j y') :
        range (fun y => (f i y).toModuli) ⊆ range fun y => (f j y).toModuli := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨z', F', h1, h2⟩ := (hf i y).exists_isChartMap (hf j y') h (hf i z)
      exact ⟨z', StableMap.toModuli_eq_iff.2 (Setoid.trans ((hf j z').equiv h1) (Setoid.symm h2))⟩
    replace h := StableMap.toModuli_eq_iff.1 h
    exact hij (Subset.antisymm (key (Setoid.symm h)) (key h))

end GromovWitten.FixedMaps
