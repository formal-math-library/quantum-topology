import Canon.Published2.LegLabels.Reparametrize
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Lemmas on linear changes of the variables on legs

Values of `Published2.LegLabels.reparametrize` as sums over all colours, on struts, and after
another change of variables.
-/

noncomputable section

namespace Published2.LegLabels

open Jacobi FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' C'' : Type}

/-- The choices of colours on the legs may be taken from any finite sets of colours that contain
the colours of the combinations. -/
theorem reparametrize_of_eq_sum_piFinset (M : C → C' →₀ k) {V L : Type} [Fintype V] [Fintype L]
    [DecidableEq L] (G : Diagram V L) (col : L → C) (s : L → Finset C')
    (hs : ∀ l, (M (col l)).support ⊆ s l) :
    reparametrize M (of k G col) =
      ∑ f ∈ Fintype.piFinset s, (∏ l, M (col l) (f l)) • of k G f := by
  rw [reparametrize_of]
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun f _ hf => ?_
  rw [Fintype.mem_piFinset, not_forall] at hf
  obtain ⟨l, hl⟩ := hf
  have h0 : ∏ l, M (col l) (f l) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ l) (Finsupp.notMem_support_iff.mp hl)
  rw [h0, zero_smul]

/-- For finitely many new colours the sum runs over all colourings of the legs by new colours. -/
theorem reparametrize_of_eq_sum [Fintype C'] (M : C → C' →₀ k) {V L : Type} [Fintype V]
    [Fintype L] [DecidableEq L] (G : Diagram V L) (col : L → C) :
    reparametrize M (of k G col) = ∑ f : L → C', (∏ l, M (col l) (f l)) • of k G f := by
  rw [reparametrize_of_eq_sum_piFinset M G col (fun _ => Finset.univ) fun _ => Finset.subset_univ _,
    Fintype.piFinset_univ]

/-- The value on a strut: both ends are expanded. -/
theorem reparametrize_strut (M : C → C' →₀ k) (x y : C) :
    reparametrize M (strut k x y) =
      (M x).sum fun a r => (M y).sum fun b s => (r * s) • strut k a b := by
  have h := reparametrize_of M (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![x, y]
  refine (Eq.trans h ?_).trans (Finset.sum_product' (M x).support (M y).support
    fun a b => (M x a * M y b) • strut k a b)
  refine Finset.sum_nbij' (fun f => (f 0, f 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    exact Finset.mem_product.mpr ⟨hf 0, hf 1⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    exact Fintype.mem_piFinset.mpr (Fin.forall_fin_two.mpr ⟨hp.1, hp.2⟩)
  · intro f _
    funext l; fin_cases l <;> rfl
  · intro p _
    rfl
  · intro f _
    rw [Fin.prod_univ_two]
    refine congrArg (fun c => _ • of k (V := Empty) (L := Fin 2) SmallDiagram.strut.graph c) ?_
    funext l; fin_cases l <;> rfl

/-- The value on a strut, for finitely many new colours, as a double sum over them. -/
theorem reparametrize_strut_eq_sum [Fintype C'] (M : C → C' →₀ k) (x y : C) :
    reparametrize M (strut k x y) = ∑ a, ∑ b, (M x a * M y b) • strut k a b := by
  rw [reparametrize_strut, Finsupp.sum_fintype _ _ fun a => by simp]
  exact Finset.sum_congr rfl fun a _ => Finsupp.sum_fintype _ _ fun b => by simp

/-- A change of variables followed by another one: every colour gets the combination of
combinations. -/
theorem reparametrize_reparametrize (M : C → C' →₀ k) (N : C' → C'' →₀ k) (x : DiagramSpace k C) :
    reparametrize N (reparametrize M x) =
      reparametrize (fun c => (M c).sum fun a r => r • N a) x := by
  classical
  have h : (reparametrize N).toLinearMap.comp (reparametrize M).toLinearMap =
      (reparametrize fun c => (M c).sum fun a r => r • N a).toLinearMap := by
    refine hom_ext fun n L _ _ G col => ?_
    let s : L → Finset C'' := fun l => (M (col l)).support.biUnion fun a => (N a).support
    have hs : ∀ f ∈ Fintype.piFinset fun l => (M (col l)).support, ∀ l,
        (N (f l)).support ⊆ s l := fun f hf l =>
      Finset.subset_biUnion_of_mem (fun a => (N a).support) (Fintype.mem_piFinset.mp hf l)
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, reparametrize_of, map_sum]
    have h1 : ∀ f ∈ Fintype.piFinset fun l => (M (col l)).support,
        reparametrize N ((∏ l, M (col l) (f l)) • of k G f) =
          ∑ g ∈ Fintype.piFinset s, (∏ l, M (col l) (f l) * N (f l) (g l)) • of k G g := by
      intro f hf
      rw [map_smul, reparametrize_of_eq_sum_piFinset N G f s (hs f hf), Finset.smul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm,
      reparametrize_of_eq_sum_piFinset _ G col s fun l => ?_]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul]
      exact (Finset.prod_univ_sum (fun l => (M (col l)).support)
        fun l a => M (col l) a * N a (g l)).symm
    · refine Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun a _ => ?_)
      exact Finsupp.support_smul
  exact LinearMap.congr_fun h x

variable (k) in
/-- A map of colours, as a change of variables, is the change of colours of the library. -/
theorem reparametrize_single (u : C → C') :
    reparametrize (fun c => Finsupp.single (u c) (1 : k)) = recolour k u := by
  refine AlgHom.toLinearMap_injective (hom_ext fun n L _ _ G col => ?_)
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, recolour_of,
    reparametrize_of_eq_sum_piFinset _ G col (fun l => {u (col l)})
      fun l => Finsupp.support_single_subset, Fintype.piFinset_singleton, Finset.sum_singleton]
  simp [Function.comp_def]

/-- Evaluating the new colours at vectors after a linear change of variables is evaluating the
old colours at the combinations of these vectors. -/
theorem crossEval_reparametrize (M : C → C' →₀ k) (v : C' → Fin 3 → k) (x : DiagramSpace k C) :
    crossEval k v (reparametrize M x) =
      crossEval k (fun c i => (M c).sum fun a r => r * v a i) x := by
  have h : (crossEval k v).comp (reparametrize M).toLinearMap =
      crossEval k fun c i => (M c).sum fun a r => r * v a i := by
    refine hom_ext fun n L _ _ G col => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, reparametrize_of, map_sum, crossEval_of]
    simp only [map_smul, crossEval_of, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finsupp.sum, Finset.prod_univ_sum, Finset.sum_mul, ← mul_assoc,
      Finset.prod_mul_distrib]
  exact LinearMap.congr_fun h x

end Published2.LegLabels

end
