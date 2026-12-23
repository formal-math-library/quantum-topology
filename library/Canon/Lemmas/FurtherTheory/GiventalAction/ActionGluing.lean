/-
The action of an R-matrix keeps the gluing laws.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.GluingLaws

/-!
# The action keeps the gluing laws

On the Deligne–Mumford spaces let `W` be a family of even multilinear classes which is natural in
the points and obeys the gluing laws of a symmetric pairing.  Then so does `RW`: pulled back to a
node, the sums over graphs leave `η⁻¹` less `ψ' + ψ''` times the edge series at the node, which is
`(R⁻¹(ψ') ⊗ R⁻¹(ψ''))η⁻¹`.

## Main results

* `FurtherTheory.ActionGluing.actionSum_relabel`, `actionSum_glueNonsep`, `actionSum_glueSep`: the
  laws for the sums over the numbers of edges.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.ActionGluing

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate} (hs : η.IsSymm)
  (R : RMatrix η)
  {W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}
  (hW : IsGluingFamily η hη W) (hWeven : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (W g n v))
  {r : ℕ} (b : Module.Basis (Fin r) ℂ V) (C : GluingCalculus M) (H : IntersectionFacts M)

include hs hW hWeven C H

/-- The action with larger bounds. -/
theorem actionSum_eq_sum {g n : ℕ} (h : 2 < 2 * g + n) {L : ℕ} (hL : 3 * g + n - 2 ≤ L)
    (v : Fin n → V) :
    actionSum W R b hη g n v =
      ∑ p ∈ Fintype.piFinset (fun _ => range L ×ˢ univ), legCoeff R b v p •
        ∑ N ∈ range L, graphCoeff M (edgeMatrix hη R b) (vertexCoeff M W b) N g n p := by
  classical
  have hc := isVertexClass_vertexCoeff C.toPsiGluingFacts W hWeven hW.relabel b
  rw [actionSum, Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_subset
    (Fintype.piFinset_subset _ _ fun _ =>
      Finset.product_subset_product_left (Finset.range_subset_range.2 hL)) fun p _ hp => ?_)
  · rw [← Finset.smul_sum]
    exact congrArg _ (Finset.sum_subset (Finset.range_subset_range.2 hL) fun N _ hN =>
      graphCoeff_eq_zero_of_edges _ _ N g n h (by simpa using hN) p)
  · obtain ⟨a, ha⟩ : ∃ a, 3 * g + n - 2 ≤ (p a).1 := by simpa [nodeIndex] using hp
    rw [Finset.sum_eq_zero fun N _ => C.graphCoeff_eq_zero_of_le H hc (edgeMatrix_symm hη R b hs) N
      h a p ha, smul_zero]

/-- The laws of the sums with a given number of edges. -/
theorem hasLoopLaw_and_hasPairLaw_of_isGluingFamily (N : ℕ) :
    HasLoopLaw M (edgeMatrix hη R b) (vertexCoeff M W b) (pairingMatrix hη b) N ∧
      HasPairLaw M (edgeMatrix hη R b) (vertexCoeff M W b) (pairingMatrix hη b) N :=
  hasLoopLaw_and_hasPairLaw C H
    (isVertexClass_vertexCoeff C.toPsiGluingFacts W hWeven hW.relabel b) (edgeMatrix_symm hη R b hs)
    (hasLoopLaw_zero b hW C.toPsiGluingFacts hs _) (hasPairLaw_zero b hW C.toPsiGluingFacts hs _) N

/-- **The action is natural in the points.** -/
theorem actionSum_relabel {g n : ℕ} (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    ComplexCohomology.pullback (M.relabel σ).hom (actionSum W R b hη g n v) =
      actionSum W R b hη g n (v ∘ σ) := by
  classical
  have hc := isVertexClass_vertexCoeff C.toPsiGluingFacts W hWeven hW.relabel b
  rw [actionSum_eq_sum hs R hW hWeven b C H h le_rfl,
    actionSum_eq_sum hs R hW hWeven b C H h le_rfl, map_sum]
  refine Finset.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) (fun p => ?_) fun p _ => ?_
  · simp only [Fintype.mem_piFinset]
    exact (Equiv.forall_congr_right (q := fun i => p i ∈ _) σ).symm
  · rw [map_smul, map_sum]
    exact congrArg₂ (· • ·)
      (Equiv.prod_comp σ fun a => b.repr (R.invCoeff (p a).1 (v a)) (p a).2).symm
      (Finset.sum_congr rfl fun N _ =>
        C.pullback_relabel_graphCoeff H hc (edgeMatrix_symm hη R b hs) N h σ p)

/-- **The action at a non-separating node.** -/
theorem actionSum_glueNonsep {g n : ℕ} (hn : 1 ≤ n) {r' : ℕ} (b' : Module.Basis (Fin r') ℂ V)
    (v : Fin n → V) :
    ComplexCohomology.pullback (M.glueNonsep rfl).hom (actionSum W R b hη (g + 1) n v) =
      ∑ i, actionSum W R b hη g (n + 2) (Fin.snoc (Fin.snoc v (b' i)) (η.dualBasis hη b' i)) := by
  classical
  have hc := isVertexClass_vertexCoeff C.toPsiGluingFacts W hWeven hW.relabel b
  have hE := edgeMatrix_symm hη R b hs
  have h' : 2 < 2 * g + (n + 2) := by omega
  obtain ⟨L, hL⟩ : ∃ L, 3 * (g + 1) + n - 2 = L + 1 := ⟨3 * (g + 1) + n - 3, by omega⟩
  rw [actionSum_eq_sum hs R hW hWeven b C H (by omega) hL.le, map_sum]
  simp only [actionSum_eq_sum hs R hW hWeven b C H h' (L := L + 1) (by omega), sum_piFinset_snoc,
    legCoeff_snoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_sum,
    Finset.sum_congr rfl fun N _ =>
      (hasLoopLaw_and_hasPairLaw_of_isGluingFamily hs R hW hWeven b C H N).1 (g + 1) g n rfl hn h'
        (L + 1) hL.le p,
    sum_range_nodeTerm _ _ _ _ _ fun x y => graphCoeff_eq_zero_of_edges _ _ L g _ h' (by omega) _,
    pairSum_sub_excess_mul _ R b hs _ _ _ (fun x y hxy => Finset.sum_eq_zero fun N _ => ?_)
      fun x y => ?_, pairSum_legPairMatrix _ b R hs b']
  · simp only [Finset.smul_sum, smul_smul, mul_assoc, loopFamily]
  · rcases hxy with hx | hy
    · exact C.graphCoeff_eq_zero_of_le H hc hE N h' (Fin.last n).castSucc _ (by simp; omega)
    · exact C.graphCoeff_eq_zero_of_le H hc hE N h' (Fin.last (n + 1)) _ (by simp; omega)
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [loopFamily, loopExcess, add_mul, C.psiClass_mul_graphCoeff H hc hE N g _ h',
      C.psiClass_mul_graphCoeff H hc hE N g _ h']
    simp [← Fin.snoc_update, Fin.update_snoc_last, loopFamily]

/-- **The action at a separating node.** -/
theorem actionSum_glueSep {g₁ n₁ g₂ n₂ : ℕ} (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) {r' : ℕ} (b' : Module.Basis (Fin r') ℂ V)
    (v : Fin (n₁ + n₂) → V) :
    ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl rfl).hom
        (actionSum W R b hη (g₁ + g₂) (n₁ + n₂) v) =
      ∑ i, pairClass
        (actionSum W R b hη g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.castAdd n₂ a)) (b' i)))
        (actionSum W R b hη g₂ (n₂ + 1)
          (Fin.snoc (fun a => v (Fin.natAdd n₁ a)) (η.dualBasis hη b' i))) := by
  classical
  have hc := isVertexClass_vertexCoeff C.toPsiGluingFacts W hWeven hW.relabel b
  have hE := edgeMatrix_symm hη R b hs
  obtain ⟨L, hL⟩ : ∃ L, 3 * (g₁ + g₂) + (n₁ + n₂) - 2 = L + 1 :=
    ⟨3 * (g₁ + g₂) + (n₁ + n₂) - 3, by omega⟩
  rw [actionSum_eq_sum hs R hW hWeven b C H (by omega) hL.le, map_sum, sum_piFinset_append]
  simp only [actionSum_eq_sum hs R hW hWeven b C H h₁ (L := L + 1) (by omega),
    actionSum_eq_sum hs R hW hWeven b C H h₂ (L := L + 1) (by omega), sum_piFinset_snoc,
    legCoeff_snoc, pairClass]
  simp only [map_sum (ComplexCohomology.pullback _), map_smul (ComplexCohomology.pullback _),
    Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (s := (univ : Finset (Fin r')))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset (Fin r')))]
  refine Finset.sum_congr rfl fun p' _ => ?_
  let P : ℕ → ℕ → ℕ × Fin r → ℕ × Fin r →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) := fun a c x y => pairClass
    (graphCoeff M (edgeMatrix hη R b) (vertexCoeff M W b) a g₁ (n₁ + 1) (Fin.snoc p x))
    (graphCoeff M (edgeMatrix hη R b) (vertexCoeff M W b) c g₂ (n₂ + 1) (Fin.snoc p' y))
  have hzero : ∀ a c x y, L ≤ a + c → P a c x y = 0 := fun a c x y hac => by
    by_cases ha : 3 * g₁ + (n₁ + 1) - 2 ≤ a
    · simp only [P, graphCoeff_eq_zero_of_edges _ _ a _ _ h₁ ha, pairClass, map_zero, zero_mul]
    · simp only [P, graphCoeff_eq_zero_of_edges _ _ c _ _ h₂ (by omega), pairClass, map_zero,
        mul_zero]
  have hfam : ∀ N x y, pairFamily M (edgeMatrix hη R b) (vertexCoeff M W b) (Fin.append p p') g₁ n₁
      g₂ n₂ (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) N x y = ∑ a ∈ range (N + 1), P a (N - a) x y :=
    fun N x y => by
      rw [pairFamily, ← Fin.sum_univ_eq_sum_range fun a => P a (N - a) x y]
      simp [blockLabel, P]
  rw [Finset.sum_congr rfl fun N _ =>
      (hasLoopLaw_and_hasPairLaw_of_isGluingFamily hs R hW hWeven b C H N).2 _ _ g₁ n₁ g₂ n₂ rfl rfl
        h₁ h₂ (L + 1) hL.le _,
    sum_range_nodeTerm _ _ _ _ _ fun x y => (hfam L x y).trans <| Finset.sum_eq_zero fun a ha =>
      hzero a (L - a) x y (by have := Finset.mem_range.1 ha; omega),
    pairSum_sub_excess_mul _ R b hs _ _ _ (fun x y hxy => ?_) fun x y => ?_,
    pairSum_legPairMatrix _ b R hs b']
  · refine Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ => Finset.smul_sum.trans
      (Finset.sum_congr rfl fun x _ => Finset.smul_sum.trans (Finset.sum_congr rfl fun y _ => ?_)))
    rw [smul_smul]
    refine congrArg₂ (· • ·) ?_ ?_
    · simp only [legCoeff, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      ring
    · simp only [hfam]
      rw [sum_range_diag_flip (L + 1) fun a c => P a c x y]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le _ _)) fun c _ hc' =>
        hzero a c x y (by simp at hc'; omega)
  · simp only [hfam]
    refine Finset.sum_eq_zero fun N _ => Finset.sum_eq_zero fun a _ => ?_
    rcases hxy with hx | hy
    · simp only [P]
      rw [C.graphCoeff_eq_zero_of_le H hc hE a h₁ (Fin.last n₁) _ (by simp; omega), pairClass,
        map_zero, zero_mul]
    · simp only [P]
      rw [C.graphCoeff_eq_zero_of_le H hc hE (N - a) h₂ (Fin.last n₂) _ (by simp; omega),
        pairClass, map_zero, mul_zero]
  · simp only [hfam, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [P]
    rw [sepExcess, add_mul, pullFst_mul_pairClass,
      pullSnd_mul_pairClass (C.isEvenClass_graphCoeff H hc hE a h₁ _),
      C.psiClass_mul_graphCoeff H hc hE a g₁ _ h₁,
      C.psiClass_mul_graphCoeff H hc hE (N - a) g₂ _ h₂]
    simp [Fin.update_snoc_last]

end FurtherTheory.ActionGluing
