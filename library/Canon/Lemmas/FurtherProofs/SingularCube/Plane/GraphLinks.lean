/-
Links which stand over a graph beside a link without crossings.
-/
import Canon.Lemmas.Diagram.LoopReversal

/-!
# Circles on a graph under a link

Some components of a link lie on the graph of a function of the plane, the others lie above the
graph and have no crossings.  The first can be moved away along the graph, so the link is trivial.

## Main result

* `FurtherProofs.SingularCube.isotopicB_unlink_of_graph`
-/

open Set Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- **Circles on a graph over the plane, under a link without crossings**, form a trivial link with
it. -/
theorem isotopicB_unlink_of_graph {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContDiff ℝ ∞ H) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : IsClosed Q) (hi : InjOn vertProj Q)
    (hv : ∀ i t, L i t ∈ Q → vertProj (deriv (L i) t) ≠ 0) (hQH : ∀ q ∈ Q, H (vertProj q) < q 2)
    (hL : ∀ q ∈ L.carrier \ Q, q 2 = H (vertProj q)) : L.IsotopicB (Knot.unlink m) := by
  classical
  have hs (i) : ContDiff ℝ ∞ fun t => vertProj (L i t) := vertProjL.contDiff.comp (L.contDiff i)
  have hz (i) : ContDiff ℝ ∞ fun t => L i t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.contDiff i)
  have hC {i t} (h : L i t ∉ Q) : L i t 2 = H (vertProj (L i t)) :=
    hL _ ⟨L.apply_mem_carrier i t, h⟩
  -- each component lies above the graph or on it
  have h1 (i) (h : ¬ ∀ t, L i t ∈ Q) (t) : L i t ∉ Q := by
    have h2 : IsClopen (L i ⁻¹' Q) := by
      refine ⟨hQ.preimage (L.contDiff i).continuous, isClosed_compl_iff.1 ?_⟩
      convert isClosed_eq (hz i).continuous (hH.continuous.comp (hs i).continuous) using 1
      exact Set.ext fun t => ⟨hC, fun h h' => (hQH _ h').ne' h⟩
    exact fun ht => (isClopen_iff.1 h2).elim (fun h2 => h2.le ht) fun h2 => h fun t => h2.ge trivial
  obtain ⟨R, hR⟩ : ∃ R, ∀ i t, ‖vertProj (L i t)‖ ≤ R := by
    choose R hR using fun i => ((L.isCompact_range_component i).image
      vertProjL.continuous).isBounded.exists_norm_le
    obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
    exact ⟨R', fun i t => (hR i _ ⟨_, ⟨t, rfl⟩, rfl⟩).trans (hR' ⟨i, rfl⟩)⟩
  let G (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[x 0, x 1, H x]
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff, hH]
  have hG0 (x) : vertProj (G x) = x := by
    ext i
    fin_cases i <;> rfl
  have hG2 (x) : G x 2 = H x := rfl
  -- the components on the graph are moved
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 * R + 1)
  let γ (u : ℝ) (i : Fin m) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    if ∀ t, L i t ∈ Q then L i t else G (vertProj (L i t) + u • b)
  have hγ {u i} (h : ∀ t, L i t ∈ Q) : γ u i = L i := funext fun t => if_pos h
  have hγ' {u i} (h : ¬ ∀ t, L i t ∈ Q) : γ u i = fun t => G (vertProj (L i t) + u • b) :=
    funext fun t => if_neg h
  have hγs (i) : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 i p.2 := by
    by_cases h : ∀ t, L i t ∈ Q
    · simp only [hγ h]
      exact (L.contDiff i).comp contDiff_snd
    · simp only [hγ' h]
      exact hG.comp (((hs i).comp contDiff_snd).add (contDiff_fst.smul contDiff_const))
  have hγu (u i) : ContDiff ℝ ∞ (γ u i) := (hγs i).comp (contDiff_prodMk_right u)
  have hd (u i t) : vertProj (deriv (γ u i) t) ≠ 0 := by
    by_cases h : ∀ t, L i t ∈ Q
    · rw [hγ h]
      exact hv i t (h t)
    · intro h0
      have h2 : vertProj (deriv (L i) t) = 0 := by
        rw [← deriv_vertProj_comp ((hγu u i).differentiable (by simp) t), hγ' h] at h0
        simpa only [hG0, deriv_add_const, deriv_vertProj_comp
          ((L.contDiff i).differentiable (by simp) t)] using h0
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
      have h4 := ((hH.differentiable (by simp) (vertProj (L i t))).hasFDerivAt.comp_hasDerivAt t
        ((hs i).differentiable (by simp) t).hasDerivAt).deriv
      rw [deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t), h2, map_zero] at h4
      refine L.deriv_ne_zero i t (eq_of_vertProj_eq_of_apply_two_eq
        (h2.trans (map_zero vertProjL).symm) (h3.symm.trans (Eq.trans ?_ h4)))
      exact congrArg (fun f => deriv f t) (funext fun t => hC (h1 i h t))
  have hL' {i j s t} (h : ¬ ∀ t, L i t ∈ Q) (h' : ¬ ∀ t, L j t ∈ Q)
      (e : vertProj (L i s) = vertProj (L j t)) : SameParam i j s t :=
    L.injective (eq_of_vertProj_eq_of_apply_two_eq e (by rw [hC (h1 i h s), hC (h1 j h' t), e]))
  have hinj (u i j s t) (e : γ u i s = γ u j t) : SameParam i j s t := by
    by_cases h : ∀ t, L i t ∈ Q <;> by_cases h' : ∀ t, L j t ∈ Q
    · rw [hγ h, hγ h'] at e
      exact L.injective e
    · rw [hγ h, hγ' h'] at e
      exact absurd (hQH _ (h s)) (by rw [e, hG0, hG2]; exact lt_irrefl _)
    · rw [hγ' h, hγ h'] at e
      exact absurd (hQH _ (h' t)) (by rw [← e, hG0, hG2]; exact lt_irrefl _)
    · rw [hγ' h, hγ' h'] at e
      exact hL' h h' (by simpa only [hG0, add_left_inj] using congrArg vertProj e)
  let F (u : ℝ) := Knot.Link.ofContDiff (γ u) (hγu u) (fun i t => by
    simp only [γ, L.periodic i t]) (fun i t h => hd u i t (by rw [h]; exact map_zero vertProjL))
    (hinj u)
  have hF : Knot.Link.IsSmoothFamily F := fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hγs i)
  have hF0 : F 0 = L := by
    refine Knot.Link.ext fun i t => ?_
    by_cases h : ∀ t, L i t ∈ Q
    · exact congrFun (hγ h) t
    · refine (congrFun (hγ' h) t).trans ?_
      rw [zero_smul, add_zero]
      exact eq_of_vertProj_eq_of_apply_two_eq (hG0 _) (hC (h1 i h t)).symm
  have h3 (i j s t) (e : vertProj (L i s) = vertProj (L j t) + (1 : ℝ) • b) : False := by
    have h4 := norm_sub_le (vertProj (L i s)) (vertProj (L j t))
    rw [sub_eq_of_eq_add' e, one_smul, PiLp.norm_single, Real.norm_eq_abs] at h4
    linarith [hR i s, hR j t, le_abs_self (2 * R + 1)]
  have h2 (i j s t) (e : vertProj (γ 1 i s) = vertProj (γ 1 j t)) : SameParam i j s t := by
    by_cases h : ∀ t, L i t ∈ Q <;> by_cases h' : ∀ t, L j t ∈ Q
    · rw [hγ h, hγ h'] at e
      exact L.injective (hi (h s) (h' t) e)
    · rw [hγ h, hγ' h', hG0] at e
      exact (h3 i j s t e).elim
    · rw [hγ' h, hγ h', hG0] at e
      exact (h3 j i t s e.symm).elim
    · rw [hγ' h, hγ' h', hG0, hG0] at e
      exact hL' h h' (add_right_cancel e)
  exact hF0 ▸ (Knot.Link.isotopic_of_isSmoothFamily hF 0 1).trans
    ((PlaneDiagram.isDiagramOf_ofLinkInjective (F 1) (hd 1)
      h2).isotopic_unlink_of_crossings_eq_empty (PlaneDiagram.crossings_ofLinkInjective (F 1) _ h2))

end FurtherProofs.SingularCube
