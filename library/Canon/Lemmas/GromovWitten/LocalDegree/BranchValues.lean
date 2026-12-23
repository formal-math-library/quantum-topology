/-
Simple covers and functions with different branch values.
-/
import Canon.Lemmas.GromovWitten.BranchMap.SpecialPoints
import Canon.Lemmas.GromovWitten.LocalDegree.Infinitesimal

/-!
# Branch values of simple covers

The branch divisor of a simple cover of a smooth curve consists of its critical values, and a
function whose branch values are all different is a simple cover of a smooth curve.

## Main results

* `GromovWitten.IsSimpleCover.branchDivisor_eq`.
* `GromovWitten.HasMarkPoles.exists_isSimpleCover`.
-/

open Set Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n k : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ} {u : Fin n → ℂ}
  {Q : Fin n → Polynomial ℂ} {f : C.carrier → ℂ} {c : Fin k → C.carrier}

/-- The branch divisor of a function on a smooth curve with a pole at every mark. -/
theorem branchDivisor_eq_sum (hC : C.nodes = 0) (hu : ∀ i, u i ≠ 0)
    (hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) {T : Finset C.carrier}
    (hT : ∀ x, ramification f x ≠ 0 → x ∈ T) :
    branchDivisor C Q u f = ∑ x ∈ T, Multiset.replicate (ramification f x) (f x) := by
  classical
  obtain ⟨hconn, -⟩ := connectedSpace_of_nodes_eq_zero hC
  obtain ⟨x₀⟩ := nonempty_carrier C
  have hsub : Subsingleton (ConnectedComponents C.carrier) := inferInstance
  have hS : finiteSpecial C u = ∅ := by
    rw [finiteSpecial, branchSet_eq_empty hC, empty_union, image_eq_empty]
    exact eq_empty_of_forall_notMem fun i hi => hu i hi
  have hK : connectedComponent (componentPoint (ConnectedComponents.mk x₀)) = univ :=
    PreconnectedSpace.connectedComponent_eq_univ _
  rw [branchDivisor, finsum_eq_single _ (ConnectedComponents.mk x₀) fun K hK' =>
    absurd (Subsingleton.elim _ _) hK', Finset.filter_false_of_mem fun i _ => hu i,
    Finset.sum_empty, add_zero, componentBranch, if_neg (hne _), hK, finsum_mem_univ,
    finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [branchWeight, hS]
  · intro x hx
    by_contra hxT
    have h0 : ramification f x = 0 := by_contra fun h => hxT (hT x h)
    exact hx (by simp [branchWeight, hS, h0])

/-- **The branch divisor of a simple cover** consists of its critical values. -/
theorem IsSimpleCover.branchDivisor_eq (h : IsSimpleCover C.mark μ f c) (hC : C.nodes = 0)
    (hu : ∀ i, u i ≠ 0) : branchDivisor C Q u f = Finset.univ.val.map fun j => f (c j) := by
  classical
  rw [branchDivisor_eq_sum (T := Finset.univ.image c) hC hu h.order_ne_top fun x hx => ?_,
    Finset.sum_image fun i _ j _ hij => h.injective hij]
  · simp only [h.ramification_eq, mem_range_self, if_true, Multiset.replicate_one]
    exact Multiset.bind_singleton _ _
  · by_contra hxc
    refine hx ?_
    rw [h.ramification_eq, if_neg fun ⟨j, hj⟩ => hxc (by simp [← hj])]

/-- A simple cover of a smooth curve has its poles at the marks. -/
theorem IsSimpleCover.hasMarkPoles (h : IsSimpleCover C.mark μ f c) (hC : C.nodes = 0)
    (hu : ∀ i, u i ≠ 0) : HasMarkPoles C μ u f where
  pos := h.pos
  mdifferentiableAt x hx := h.mdifferentiableAt x fun i => hx i (hu i)
  order_mark i _ := h.order_mark i
  node_eq k := by
    have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
    exact isEmptyElim k

/-- **A function with different branch values is a simple cover** of a smooth curve, whose critical
points can be numbered like its branch values. -/
theorem HasMarkPoles.exists_isSimpleCover (hf : HasMarkPoles C μ u f) {b : Fin k → ℂ}
    (hb : Injective b) (h : branchDivisor C Q u f = Finset.univ.val.map b) :
    ∃ c : Fin k → C.carrier, IsSimpleCover C.mark μ f c ∧ ∀ j, f (c j) = b j := by
  classical
  have := C.compactSpace
  have hnd : (branchDivisor C Q u f).Nodup := h ▸ Finset.univ.nodup.map hb
  obtain ⟨hC, hconn, hu, hne, hram, -⟩ := hf.of_nodup hnd
  obtain ⟨x₀⟩ := nonempty_carrier C
  have hfin : {x | ramification f x ≠ 0}.Finite := by
    have h1 := finite_ramification hf.mdifferentiableAt_of_notMem hf.order_neg (hne x₀)
    simpa [PreconnectedSpace.connectedComponent_eq_univ] using h1
  have hsum := branchDivisor_eq_sum (Q := Q) hC hu hne (T := hfin.toFinset) fun x hx =>
    hfin.mem_toFinset.2 hx
  have hex : ∀ j, ∃ x, ramification f x ≠ 0 ∧ f x = b j := fun j => by
    have h1 : b j ∈ branchDivisor C Q u f := h ▸ Multiset.mem_map_of_mem b (Finset.mem_univ j)
    rw [hsum, Multiset.mem_sum] at h1
    obtain ⟨x, -, hx⟩ := h1
    exact ⟨x, (Multiset.mem_replicate.1 hx).1, (Multiset.mem_replicate.1 hx).2.symm⟩
  choose c hc hcb using hex
  refine ⟨c, isSimpleCover_of_card C.injective_mark hf.pos (fun i j hij => hb ?_)
    (fun x hx => hf.mdifferentiableAt x fun i _ => hx i) (fun i => hf.order_mark i (hu i))
    (fun j => ?_) ?_ ?_, hcb⟩
  · rw [← hcb, ← hcb, hij]
  · have h1 := order_sub_untop₀_sub_one hf.mdifferentiableAt_of_notMem
      (fun hp => hc j (ramification_eq_zero (hf.order_neg _ hp))) (hne (c j))
    have h2 := hram (c j)
    have h3 := hc j
    rw [← WithTop.coe_untop₀_of_ne_top (hne (c j))]
    exact congrArg _ (by omega)
  · have h1 := hf.card_branchDivisor (Q := Q) fun i hi => absurd hi (hu i)
    rw [h, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h1
    rw [(connectedSpace_of_nodes_eq_zero hC).2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have : ((∑ i, μ i : ℕ) : ℤ) = ∑ i, (μ i : ℤ) := by push_cast; rfl
    omega
  · exact pos_card_of_order_ne_top (fun x hx => hf.mdifferentiableAt x fun i _ => hx i) (hne x₀)

end GromovWitten
