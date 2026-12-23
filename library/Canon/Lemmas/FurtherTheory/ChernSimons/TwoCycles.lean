/-
Smooth two-cycles of a manifold with smooth extensions bound.
-/
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles

/-!
# Smooth two-cycles bound

Let `N` be a manifold in which maps that are smooth near compact subsets of vector spaces of
dimension at most three extend smoothly. Every smooth two-cycle of `N` is a boundary: its simplices
are collapsed and moved to a constant by homotopies that agree on common faces.

## Main results

* `Manifold.exists_chainBoundary_eq_two`
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]

/-- The image of the prism over the standard simplex of dimension `k`. -/
def prism (k : ℕ) {F : ℝ × (Fin k → ℝ) → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) J ∞ F) : SmoothSimplex J N (k + 1) →₀ ℤ :=
  pushChain hF (k + 1) (crossOne k (Finsupp.single SmoothSimplex.unitPath 1)
    (Finsupp.single (SmoothSimplex.standard k) 1))

/-- The boundary of the prism over a triangle, when its sides are given by homotopies of the
faces. -/
theorem chainBoundary_prism_two [IsManifold J ∞ N] {F : ℝ × (Fin 2 → ℝ) → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ F) {F' : Fin 3 → ℝ × (Fin 1 → ℝ) → N}
    (hF' : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) J ∞ (F' i))
    (heq : ∀ (i : Fin 3) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ u : stdSimplex ℝ (Fin 2),
      F (t, Fin.tail (stdSimplex.map i.succAbove u).1) = F' i (t, Fin.tail u.1)) :
    chainBoundary 2 (prism 2 hF) +
        ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • prism 1 (hF' i) =
      Finsupp.single ((SmoothSimplex.standard 2).map
        (f := fun v => F (1, v)) (hF.comp (contMDiff_const.prodMk contMDiff_id))) 1 -
      Finsupp.single ((SmoothSimplex.standard 2).map
        (f := fun v => F (0, v)) (hF.comp (contMDiff_const.prodMk contMDiff_id))) 1 := by
  let ι := Finsupp.single (SmoothSimplex.standard 2) (1 : ℤ)
  have h := congrArg (pushChain hF 2)
    (chainBoundary_crossOne_two (J := 𝓘(ℝ, Fin 2 → ℝ)) SmoothSimplex.unitPath ι)
  rw [map_add, ← chainBoundary_pushChain, map_sub, pushChain_pushChain, pushChain_pushChain] at h
  have hface : pushChain hF 2
      (crossOne 1 (Finsupp.single SmoothSimplex.unitPath 1) (chainBoundary 1 ι)) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • prism 1 (hF' i) := by
    rw [chainBoundary_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, prism]
    refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
    simp only [crossOne_single, one_mul, one_smul, map_sum, map_smul, pushChain_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (fun τ => (-1 : ℤ) ^ (j : ℕ) • Finsupp.single τ (1 : ℤ))
      (Subtype.ext (funext fun x => ?_))
    refine heq i (SmoothSimplex.unitPath.1 (stdSimplex.map (edgeMap j) x)) ?_
      (stdSimplex.map j.predAbove x)
    exact ⟨(stdSimplex.map (edgeMap j) x).2.1 1,
      stdSimplex.le_one (stdSimplex.map (edgeMap j) x) (1 : Fin 2)⟩
  rw [hface] at h
  refine h.trans ?_
  simp only [ι, pushChain_single]
  rfl

/-- Smooth two-cycles bound in a manifold with smooth extensions. -/
theorem exists_chainBoundary_eq_two [IsManifold J ∞ N] (hext : HasSmoothExtensions J N) (e₀ : N)
    {c : SmoothSimplex J N 2 →₀ ℤ} (hc : chainBoundary 1 c = 0) :
    ∃ e : SmoothSimplex J N 3 →₀ ℤ, chainBoundary 2 e = c := by
  obtain ⟨h₀, hh₀⟩ := exists_collapseHomotopy_zero hext e₀
  obtain ⟨h₁, hh₁, hr₁⟩ := exists_collapseHomotopy_succ hext (Nat.zero_le 1) hh₀
    fun σ i j t y hy hi hj => by
      obtain rfl | hij := eq_or_ne i j
      · rfl
      have : y i + y j = 1 := by
        rw [← hy, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j
        all_goals first | exact absurd rfl hij | (simp [add_comm])
      linarith
  obtain ⟨h₂, hh₂, hr₂⟩ := exists_collapseHomotopy_succ hext le_rfl hh₁
    fun σ i j t y hy hi hj => hr₁.facePiece_eq (Nat.zero_le 1) σ t hy hi hj
  -- the deformation of the standard simplex to its collapse
  let B : ∀ k : ℕ, ℝ × (Fin k → ℝ) → Fin k → ℝ := fun k q =>
    (1 - q.1) • q.2 + q.1 • Fin.tail (faceCollapseIter 2 (barycentric q.2)).1
  have hBs : ∀ k : ℕ, k ≤ 3 → ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞ (B k) :=
    fun k hk => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine (((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (contDiff_pi.2 fun j => contDiff_iff_contDiffAt.2 fun q => ?_))).contMDiff
    exact contDiffAt_pi.1 ((contDiffAt_faceCollapseIter hk 2
      (hasLargeCoord_of_sum hk (sum_barycentric q.2))).comp q
      ((contDiff_barycentric k).comp contDiff_snd).contDiffAt) j.succ
  choose f₁ hf₁ hf₁u using fun τ : SmoothSimplex J N 1 =>
    τ.exists_contMDiff_extension hext (by norm_num)
  choose f₂ hf₂ hf₂u using fun σ : SmoothSimplex J N 2 =>
    σ.exists_contMDiff_extension hext (by norm_num)
  -- the homotopies of the simplices and of their faces
  let A₂ : SmoothSimplex J N 2 → ℝ × (Fin 2 → ℝ) → N := fun σ q => f₂ σ (B 2 q)
  let A₁ : SmoothSimplex J N 1 → ℝ × (Fin 1 → ℝ) → N := fun τ q => f₁ τ (B 1 q)
  let C₂ : SmoothSimplex J N 2 → ℝ × (Fin 2 → ℝ) → N := fun σ q => h₂ σ q.1 (barycentric q.2)
  let C₁ : SmoothSimplex J N 1 → ℝ × (Fin 1 → ℝ) → N := fun τ q =>
    h₁ τ (homotopyTime q.1) (faceCollapse (barycentric q.2)).1
  have hA₂ : ∀ σ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ (A₂ σ) :=
    fun σ => (hf₂ σ).comp (hBs 2 (by norm_num))
  have hA₁ : ∀ τ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) J ∞ (A₁ τ) :=
    fun τ => (hf₁ τ).comp (hBs 1 (by norm_num))
  have hC₂ : ∀ σ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ (C₂ σ) := fun σ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hh₂.smooth σ
  have hC₁ : ∀ τ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) J ∞ (C₁ τ) := fun τ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hp : ContDiff ℝ ∞ fun q : ℝ × (Fin 1 → ℝ) =>
        (homotopyTime q.1, Fin.tail (faceCollapse (barycentric q.2)).1) :=
      (contDiff_homotopyTime.comp contDiff_fst).prodMk (contDiff_pi.2 fun j =>
        contDiff_iff_contDiffAt.2 fun q => contDiffAt_pi.1 (ContDiffAt.comp
          (f := fun q : ℝ × (Fin 1 → ℝ) => barycentric q.2) (g := fun z => (faceCollapse z).1) q
          (contDiffAt_faceCollapse (hasLargeCoord_of_sum (by norm_num) (sum_barycentric q.2)))
          ((contDiff_barycentric 1).comp contDiff_snd).contDiffAt) j.succ)
    refine ((hh₁.smooth τ).comp hp.contMDiff).congr fun q => ?_
    show h₁ _ _ (faceCollapse (barycentric q.2)).1 =
      h₁ _ _ (barycentric (Fin.tail (faceCollapse (barycentric q.2)).1))
    rw [barycentric_tail (faceCollapse (barycentric q.2)).2.2]
  let T := Finsupp.linearCombination ℤ fun σ : SmoothSimplex J N 2 =>
    prism 2 (hA₂ σ) + prism 2 (hC₂ σ)
  let L := Finsupp.linearCombination ℤ fun τ : SmoothSimplex J N 1 =>
    prism 1 (hA₁ τ) + prism 1 (hC₁ τ)
  have key : ∀ σ : SmoothSimplex J N 2, chainBoundary 2 (T (Finsupp.single σ 1)) +
      L (chainBoundary 1 (Finsupp.single σ 1)) =
        Finsupp.single (SmoothSimplex.const J N 2 e₀) 1 - Finsupp.single σ 1 := fun σ => by
    have eA := chainBoundary_prism_two (hA₂ σ) (fun i => hA₁ (σ.comap i.succAbove))
      fun i t ht u => by
        have hd := convex_stdSimplex ℝ (Fin 2) u.2 (faceCollapseIter 2 u.1).2
          (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (sub_add_cancel 1 t)
        have hm : (stdSimplex.map i.succAbove ⟨_, hd⟩).1 =
            (1 - t) • (stdSimplex.map i.succAbove u).1 +
              t • (stdSimplex.map i.succAbove (faceCollapseIter 2 u.1)).1 := by
          show FunOnFinite.linearMap ℝ ℝ i.succAbove
            ((1 - t) • u.1 + t • (faceCollapseIter 2 u.1).1) = _
          rw [map_add, map_smul, map_smul]
          rfl
        show f₂ σ ((1 - t) • Fin.tail (stdSimplex.map i.succAbove u).1 + t • Fin.tail
            (faceCollapseIter 2 (barycentric (Fin.tail (stdSimplex.map i.succAbove u).1))).1) =
          f₁ (σ.comap i.succAbove) ((1 - t) • Fin.tail u.1 +
            t • Fin.tail (faceCollapseIter 2 (barycentric (Fin.tail u.1))).1)
        rw [barycentric_tail u.2.2, barycentric_tail (stdSimplex.map i.succAbove u).2.2,
          faceCollapseIter_map_succAbove (by norm_num)]
        refine Eq.trans ?_ (hf₁u (σ.comap i.succAbove) ⟨_, hd⟩).symm
        refine Eq.trans ?_ (hf₂u σ (stdSimplex.map i.succAbove ⟨_, hd⟩))
        rw [hm]
        rfl
    have eC := chainBoundary_prism_two (hC₂ σ) (fun i => hC₁ (σ.comap i.succAbove))
      fun i t ht u => by
        show h₂ σ t (barycentric (Fin.tail (stdSimplex.map i.succAbove u).1)) =
          h₁ _ (homotopyTime t) (faceCollapse (barycentric (Fin.tail u.1))).1
        rw [barycentric_tail u.2.2, barycentric_tail (stdSimplex.map i.succAbove u).2.2]
        exact hr₂ σ i t ht u
    have e0 : (SmoothSimplex.standard 2).map (f := fun v => A₂ σ (0, v))
        ((hA₂ σ).comp (contMDiff_const.prodMk contMDiff_id)) = σ :=
      SmoothSimplex.standard_map_eq σ _ fun u => by
        show f₂ σ ((1 - (0 : ℝ)) • Fin.tail u.1 + (0 : ℝ) • _) = σ.1 u
        rw [sub_zero, one_smul, zero_smul, add_zero, hf₂u]
    have e1 : (SmoothSimplex.standard 2).map (f := fun v => A₂ σ (1, v))
        ((hA₂ σ).comp (contMDiff_const.prodMk contMDiff_id)) =
        (SmoothSimplex.standard 2).map (f := fun v => C₂ σ (0, v))
          ((hC₂ σ).comp (contMDiff_const.prodMk contMDiff_id)) :=
      Subtype.ext (funext fun u => by
        show f₂ σ ((1 - (1 : ℝ)) • Fin.tail u.1 + (1 : ℝ) • Fin.tail
          (faceCollapseIter 2 (barycentric (Fin.tail u.1))).1) = h₂ σ 0 (barycentric (Fin.tail u.1))
        rw [sub_self, zero_smul, zero_add, one_smul, barycentric_tail u.2.2, hf₂u, hh₂.start])
    have e2 : (SmoothSimplex.standard 2).map (f := fun v => C₂ σ (1, v))
        ((hC₂ σ).comp (contMDiff_const.prodMk contMDiff_id)) = SmoothSimplex.const J N 2 e₀ :=
      Subtype.ext (funext fun u => by
        show h₂ σ 1 (barycentric (Fin.tail u.1)) = e₀
        rw [barycentric_tail u.2.2, hh₂.finish])
    rw [e0, e1] at eA
    rw [e2] at eC
    have := congrArg₂ (· + ·) eA eC
    simp only [T, L, chainBoundary_single, map_sum, map_smul, Finsupp.linearCombination_single,
      one_smul, map_add, smul_add, Finset.sum_add_distrib] at this ⊢
    rw [add_add_add_comm, this]
    abel
  let s : ∀ k, (SmoothSimplex J N k →₀ ℤ) →ₗ[ℤ] ℤ := fun k =>
    Finsupp.linearCombination ℤ fun _ => 1
  have hsum : ∀ d : SmoothSimplex J N 2 →₀ ℤ, chainBoundary 2 (T d) + L (chainBoundary 1 d) =
      Finsupp.single (SmoothSimplex.const J N 2 e₀) (s 2 d) - d ∧ s 1 (chainBoundary 1 d) = s 2 d :=
    fun d => by
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        refine ⟨?_, by rw [map_add, map_add, map_add, ha.2, hb.2]⟩
        rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, ha.1, hb.1,
          Finsupp.single_add]
        abel
      | single σ n =>
        rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
        refine ⟨?_, ?_⟩
        · simp only [map_smul, ← smul_add, key, smul_sub]
          simp [s]
        · simp only [map_smul, chainBoundary_single, map_sum, s, Finsupp.linearCombination_single]
          simp [Fin.sum_univ_succ]
  obtain ⟨h, h0⟩ := hsum c
  rw [hc, map_zero] at h0
  rw [hc, map_zero, add_zero, ← h0, Finsupp.single_zero, zero_sub] at h
  exact ⟨-T c, by rw [map_neg, h, neg_neg]⟩

end Manifold
