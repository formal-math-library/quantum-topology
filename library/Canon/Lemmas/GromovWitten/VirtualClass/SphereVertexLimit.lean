/-
Limits of polar maps on spheres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.HolomorphicLimit
import Canon.Lemmas.GromovWitten.VirtualClass.LaurentLimit
import Canon.Lemmas.GromovWitten.VirtualClass.NodeCurve

/-!
# Limits of polar maps on spheres

Polynomials with converging coefficients are converging polar maps.  So are the sums of polynomials
on the curves `z w = b`, also when a node arises.

## Main results

* `GromovWitten.IsPointMap.isLimit`: polynomials.
* `GromovWitten.IsNodeMap.isLimit`: sums of polynomials on `z w = b`.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint StableMappingClass.Recon Polynomial
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {α : Type*} {l : Filter α} {R₁ R : ℝ}

/-- **Limits of polynomials.** -/
theorem IsPointMap.isLimit {μ : Fin 1 → ℕ} (h1 : 1 ≤ R₁) (h2 : R₁ < R) {P₀ : PolarMap μ}
    {D₀ : Fin 1 → ℂ → P₀.curve.carrier} (hD₀ : P₀.IsRoots R D₀) {P : α → PolarMap μ}
    {D : ∀ a, Fin 1 → ℂ → (P a).curve.carrier} (hD : ∀ a, (P a).IsRoots R (D a))
    {Q₀ : ℂ[X]} {j₀ : OnePoint ℂ → P₀.curve.carrier}
    (h₀ : IsPointMap Q₀ P₀ (fun i => curveDeriv (D₀ i) 0 1) j₀) {Q : α → ℂ[X]}
    {j : ∀ a, OnePoint ℂ → (P a).curve.carrier}
    (h : ∀ a, IsPointMap (Q a) (P a) (fun i => curveDeriv (D a i) 0 1) (j a))
    (hQ₀ : Q₀.natDegree = μ 0) (hQ : ∀ a, (Q a).natDegree = μ 0)
    (hlim : ∀ k, Tendsto (fun a => (Q a).coeff k) l (𝓝 (Q₀.coeff k))) :
    P₀.IsLimit l R₁ D₀ P D := by
  have hμ := hD₀.pos (h1.trans_lt h2) 0
  have hfun : ∀ {Q : ℂ[X]} {P : PolarMap μ} {t j}, IsPointMap Q P t j → ∀ x,
      P.toFun (j x) = OnePoint.map (fun z => Q.eval z) x := fun h x => by
    induction x using OnePoint.rec with
    | infty =>
      rw [← h.mark, (PolarMap.toFun_eq_infty_iff _ _).2 (mem_range_self 0), OnePoint.map_infty]
    | coe z => exact h.toFun_apply z
  refine PolarMap.IsLimit.of_sphere h1 h2 hD₀ hD h₀.mdifferentiable h₀.bijective h₀.nodes
    (.of_forall fun a => ⟨(h a).mdifferentiable, (h a).bijective, (h a).nodes⟩)
    (A := fun _ w => sphereInv w) (c := fun _ _ => 1)
    (fun _ => (mdifferentiable_sphereInv.comp CFT.mdifferentiable_coe_onePoint) 0) (fun i => ?_)
    (fun _ => tendsto_const_nhds) (.of_forall fun a i => ?_) fun x => ?_
  · rw [Subsingleton.elim i 0, sphereInv_zero]
    exact ⟨h₀.mark, h₀.vector.symm⟩
  · rw [Subsingleton.elim i 0, sphereInv_zero, one_mul]
    exact ⟨(h a).mark, (h a).vector.symm⟩
  · simp only [hfun h₀, hfun (h _)]
    exact tendsto_map_eval hμ (.of_forall hQ) hQ₀ hlim x

variable {μ : Fin 2 → ℕ} {P₀ : PolarMap μ} {D₀ : Fin 2 → ℂ → P₀.curve.carrier} {P : α → PolarMap μ}
  {D : ∀ a, Fin 2 → ℂ → (P a).curve.carrier} {p₀ q₀ : ℂ[X]} {p q : α → ℂ[X]} {b₀ c₀ : ℂ}
  {b c : α → ℂ} {j₀ : Fin 2 → OnePoint ℂ → P₀.curve.carrier}
  {j : ∀ a, Fin 2 → OnePoint ℂ → (P a).curve.carrier}

/-- The coefficients of the second summand. -/
theorem tendsto_coeff_comp (hq : ∀ k, Tendsto (fun a => (q a).coeff k) l (𝓝 (q₀.coeff k)))
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (k : ℕ) :
    Tendsto (fun a => ((q a).comp (C (b a) * X) + C (c a)).coeff k) l
      (𝓝 ((q₀.comp (C b₀ * X) + C c₀).coeff k)) := by
  simp only [coeff_add, comp_C_mul_X_coeff, coeff_C]
  refine ((hq k).mul (hb.pow k)).add ?_
  split_ifs
  exacts [hc, tendsto_const_nhds]

theorem natDegree_comp_add_le (q : ℂ[X]) (b c : ℂ) :
    (q.comp (C b * X) + C c).natDegree ≤ q.natDegree := by
  rw [natDegree_add_C]
  exact natDegree_comp_le.trans (mul_le_of_le_one_right (Nat.zero_le _)
    ((natDegree_C_mul_le b X).trans natDegree_X_le))

/-- Limits of curves without a node. -/
theorem IsNodeMap.isLimit_of_ne (h1 : 1 ≤ R₁) (h2 : R₁ < R) (hD₀ : P₀.IsRoots R D₀)
    (hD : ∀ a, (P a).IsRoots R (D a))
    (h₀ : IsNodeMap p₀ q₀ b₀ c₀ P₀ (fun i => curveDeriv (D₀ i) 0 1) j₀)
    (h : ∀ a, IsNodeMap (p a) (q a) (b a) (c a) (P a) (fun i => curveDeriv (D a i) 0 1) (j a))
    (hp₀ : p₀.natDegree = μ 0) (hp : ∀ a, (p a).natDegree = μ 0)
    (hq₀ : q₀.natDegree = μ 1) (hq : ∀ a, (q a).natDegree = μ 1)
    (hpl : ∀ k, Tendsto (fun a => (p a).coeff k) l (𝓝 (p₀.coeff k)))
    (hql : ∀ k, Tendsto (fun a => (q a).coeff k) l (𝓝 (q₀.coeff k)))
    (hbl : Tendsto b l (𝓝 b₀)) (hcl : Tendsto c l (𝓝 c₀)) (hb₀ : b₀ ≠ 0) :
    P₀.IsLimit l R₁ D₀ P D := by
  have hμ := hD₀.pos (h1.trans_lt h2)
  have hb : ∀ᶠ a in l, b a ≠ 0 := hbl.eventually_ne hb₀
  refine PolarMap.IsLimit.of_sphere h1 h2 hD₀ hD (h₀.mdifferentiable 0) (h₀.bijective hb₀)
    (h₀.nodes hb₀) (j := fun a => j a 0)
    (hb.mono fun a ha => ⟨(h a).mdifferentiable 0, (h a).bijective ha, (h a).nodes ha⟩)
    (A := ![fun w => sphereInv w, fun w => (b₀ * w : ℂ)]) (c := ![fun _ => 1, fun a => b₀ / b a])
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨tendsto_const_nhds, ?_⟩) (hb.mono fun a ha =>
      Fin.forall_fin_two.2 ⟨?_, ?_⟩) fun x => ?_
  · exact (mdifferentiable_sphereInv.comp CFT.mdifferentiable_coe_onePoint) 0
  · exact (CFT.mdifferentiable_coe_onePoint _).comp (0 : ℂ)
      (differentiableAt_id.const_mul b₀).mdifferentiableAt
  · exact ⟨(h₀.mark 0).trans (congrArg _ sphereInv_zero.symm), (h₀.vector 0).symm⟩
  · refine ⟨(h₀.mark 1).trans ?_, ?_⟩
    · simp [← h₀.apply_zero hb₀]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, h₀.apply_mul hb₀]
      exact (h₀.vector 1).symm
  · have h3 := (tendsto_const_nhds (x := b₀)).div hbl hb₀
    rwa [div_self hb₀] at h3
  · refine ⟨((h a).mark 0).trans (congrArg _ sphereInv_zero.symm), ?_⟩
    exact ((h a).vector 0).symm.trans (one_mul _).symm
  · refine ⟨((h a).mark 1).trans ?_, ?_⟩
    · simp [← (h a).apply_zero ha]
    · have h3 : ∀ u, b₀ * u = b a * (b₀ / b a * u) := fun u => by
        rw [← mul_assoc, mul_div_cancel₀ _ ha]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, h3, (h a).apply_mul ha]
      refine (curveDeriv_comp_mul (F := fun w : ℂ => j a 1 (sphereInv w)) ?_ _).trans ?_
      · exact ((h a).mdifferentiable 1 _).comp (0 : ℂ)
          ((mdifferentiable_sphereInv.comp CFT.mdifferentiable_coe_onePoint) 0)
      · rw [(h a).vector 1]
  · rw [h₀.toFun_eq_laurentMap hb₀]
    have h3 : (fun y : α × OnePoint ℂ => laurentMap (p y.1)
        ((q y.1).comp (C (b y.1) * X) + C (c y.1)) y.2) =ᶠ[l ×ˢ 𝓝 x]
          fun y => (P y.1).toFun (j y.1 0 y.2) :=
      (tendsto_fst.eventually hb).mono fun y hy => ((h y.1).toFun_eq_laurentMap hy y.2).symm
    refine Tendsto.congr' h3 ?_
    have hr := tendsto_coeff_comp hql hbl hcl
    have hrd : ∀ {q : ℂ[X]} {b c : ℂ}, q.natDegree = μ 1 → b ≠ 0 →
        (q.comp (C b * X) + C c).natDegree = μ 1 := fun hq hb => by
      rw [natDegree_add_C, natDegree_comp, natDegree_C_mul_X _ hb, mul_one, hq]
    rcases eq_or_ne x ((0 : ℂ) : OnePoint ℂ) with rfl | hx
    · have h4 := (tendsto_laurentMap (hμ 1) (hb.mono fun a ha => hrd (hq a) ha) (hrd hq₀ hb₀) hr
        (.of_forall fun a => (hp a).le) hp₀.le hpl (x := sphereInv ((0 : ℂ) : OnePoint ℂ))
          (by simp)).comp (tendsto_id.prodMap (continuous_sphereInv.tendsto _))
      simpa only [comp_def, Prod.map_fst, Prod.map_snd, id_eq, laurentMap_sphereInv] using h4
    · exact tendsto_laurentMap (hμ 0) (.of_forall hp) hp₀ hpl
        (hb.mono fun a ha => (hrd (hq a) ha).le) (hrd hq₀ hb₀).le hr hx

/-- **Limits of polar maps on the curves `z w = b`.** -/
theorem IsNodeMap.isLimit (h1 : 1 ≤ R₁) (h2 : R₁ < R) (hD₀ : P₀.IsRoots R D₀)
    (hD : ∀ a, (P a).IsRoots R (D a))
    (h₀ : IsNodeMap p₀ q₀ b₀ c₀ P₀ (fun i => curveDeriv (D₀ i) 0 1) j₀)
    (h : ∀ a, IsNodeMap (p a) (q a) (b a) (c a) (P a) (fun i => curveDeriv (D a i) 0 1) (j a))
    (hp₀ : p₀.natDegree = μ 0) (hp : ∀ a, (p a).natDegree = μ 0)
    (hq₀ : q₀.natDegree = μ 1) (hq : ∀ a, (q a).natDegree = μ 1)
    (hpl : ∀ k, Tendsto (fun a => (p a).coeff k) l (𝓝 (p₀.coeff k)))
    (hql : ∀ k, Tendsto (fun a => (q a).coeff k) l (𝓝 (q₀.coeff k)))
    (hbl : Tendsto b l (𝓝 b₀)) (hcl : Tendsto c l (𝓝 c₀)) : P₀.IsLimit l R₁ D₀ P D := by
  rcases ne_or_eq b₀ 0 with hb₀ | rfl
  · exact isLimit_of_ne h1 h2 hD₀ hD h₀ h hp₀ hp hq₀ hq hpl hql hbl hcl hb₀
  have hR : 1 < R := h1.trans_lt h2
  have hμ := hD₀.pos hR
  obtain ⟨z, κ, hz, hκ, hzκ⟩ := h₀.exists_isCoordinateSystem
  choose f hf using fun a => h₀.exists_map (j a)
  have hfd := fun a => h₀.mdifferentiable_of_apply (h a) (hf a)
  refine PolarMap.IsLimit.of_tendsto h1 h2 hD₀ hD hz (h := f) (c := fun _ _ => 1) ?_
    (.of_forall hfd) (.of_forall fun a i => ?_) (fun _ => tendsto_const_nhds)
    (.of_forall fun a i => ?_) fun i u hu => ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr ε hε
    have h3 := hbl.norm
    rw [norm_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds (pow_pos hr 2))] with a ha
    exact h₀.isNearlyWithinBy (h a) (hf a) hκ hzκ hr ha hε.le
  · rw [h₀.mark, hf, (h a).mark]
  · have h3 : (0 : ℂ) ∈ rootDisc (μ i) R := zero_mem_rootDisc hR
    have h4 := curveDeriv_comp_congr (A := fun w : ℂ => j₀ i (sphereInv w)) (A' := D₀ i) (h := f a)
      ((h₀.mdifferentiable i _).comp (0 : ℂ)
        ((mdifferentiable_sphereInv.comp CFT.mdifferentiable_coe_onePoint) 0))
      ((hD₀.isLocalDiffeomorphAt i 0 h3).contMDiffAt.mdifferentiableAt (by simp))
      (by rw [sphereInv_zero, ← h₀.mark, hD₀.apply_zero]) (h₀.vector i).symm (hfd a _)
    simp only [hf] at h4
    rw [← h4, one_mul, (h a).vector]
  · obtain ⟨k, x, hx⟩ := h₀.exists_apply_eq (D₀ i u)
    have hx0 : x ≠ ((0 : ℂ) : OnePoint ℂ) := by
      rintro rfl
      obtain ⟨s, hs⟩ := h₀.mem_branchSet.2 ⟨rfl, k, rfl⟩
      refine hD₀.toFun_branch s ?_
      rw [hs, hx, hD₀.toFun_apply i u hu, sphereInv_sphereInv, coe_pow_mem_sphereDisc]
      exact hu
    rw [← hx, ← (h₀.isOpenEmbedding k).map_nhds_eq, prod_map_right, tendsto_map'_iff]
    simp only [comp_def, Prod.map_fst, Prod.map_snd, id_eq, hf]
    have hne : ∀ᶠ y : α × OnePoint ℂ in l ×ˢ 𝓝 x, y.2 ≠ ((0 : ℂ) : OnePoint ℂ) :=
      tendsto_snd.eventually_ne hx0
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [h₀.toFun_zero hx0]
      refine Tendsto.congr' (hne.mono fun y hy => ((h y.1).toFun_zero hy).symm) ?_
      exact tendsto_laurentMap (hμ 0) (.of_forall hp) hp₀ hpl (.of_forall fun a =>
        (natDegree_comp_add_le _ _ _).trans (hq a).le) ((natDegree_comp_add_le _ _ _).trans hq₀.le)
          (tendsto_coeff_comp hql hbl hcl) hx0
    · rw [h₀.toFun_one hx0]
      refine Tendsto.congr' (hne.mono fun y hy => ((h y.1).toFun_one hy).symm) ?_
      exact tendsto_laurentMap (hμ 1) (.of_forall hq) hq₀ hql (.of_forall fun a =>
        (natDegree_comp_add_le _ _ _).trans (hp a).le) ((natDegree_comp_add_le _ _ _).trans hp₀.le)
          (tendsto_coeff_comp hpl hbl hcl) hx0

end GromovWitten
