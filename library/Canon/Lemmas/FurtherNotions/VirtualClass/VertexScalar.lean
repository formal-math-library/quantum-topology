/-
The scalars act on the polar maps that belong to the vectors of the charts at the vertices.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.SphereRoots
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModel
import Canon.Lemmas.FurtherNotions.VirtualClass.Dilation

/-!
# Scalars on the charts at the vertices

A scalar `s` acts on the vectors of the chart at a vertex of a fixed map.  If a polar map belongs to
a vector `x`, then the polar map multiplied by `s ^ m` belongs to `s x`.

## Main definitions

* `GromovWitten.VertexModel.IsHomogeneous`: the scalars act on the polar maps of a chart.

## Main results

* `GromovWitten.VertexModel.isHomogeneous_stable`, `GromovWitten.VertexModel.isHomogeneous_cover`,
  `GromovWitten.VertexModel.isHomogeneous_node`: they do so at all kinds of vertices.
-/

open Function Set OnePoint Filter Topology StableMappingClass.Moduli GromovWitten.FixedMaps
open StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The velocity at infinity of a sphere with another coordinate. -/
private theorem curveDeriv_sphereInv_dilation {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {J : OnePoint ℂ → X} (hJ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) J) (s : ℂˣ) :
    curveDeriv (fun w : ℂ => J (dilation s⁻¹ • sphereInv w)) 0 1 =
      s * curveDeriv (fun w : ℂ => J (sphereInv w)) 0 1 := by
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => J (sphereInv w) :=
    hJ.comp mdifferentiable_sphereInv_coe
  have h2 := curveDeriv_comp_deriv (J := fun w : ℂ => J (sphereInv w)) (σ := fun w => s * w)
    (u := 0) (h1 _) (by fun_prop)
  have h3 : deriv (fun w : ℂ => (s : ℂ) * w) 0 = s := by simp
  rw [h3, mul_zero] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun F : ℂ → X => curveDeriv F 0 1) (funext fun w => ?_)
  rw [← dilation_smul_coe, sphereInv_dilation]

/-- The scaled polynomial at a point with the other coordinate. -/
private theorem eval_scaleRoots_eq (Q : ℂ[X]) (s : ℂˣ) (w : ℂ) :
    (Q.scaleRoots (s : ℂ)).eval w = (s : ℂ) ^ Q.natDegree * Q.eval ((s⁻¹ : ℂˣ) * w) := by
  rw [← scaleRoots_eval_mul, Units.mul_inv_cancel_left]

/-- **Scalars** at the end of one cover. -/
theorem IsPointMap.smul {μ : Fin 1 → ℕ} {Q : ℂ[X]} {P : PolarMap μ} {t : Fin 1 → ℂ}
    {j : OnePoint ℂ → P.curve.carrier} (h : IsPointMap Q P t j) (hQ : Q.natDegree = μ 0) {s u : ℂˣ}
    (hs : s ^ μ 0 = u) : IsPointMap (Q.scaleRoots (s : ℂ)) (u • P) (fun k => s * t k)
      fun x => j (dilation s⁻¹ • x) where
  mdifferentiable := h.mdifferentiable.comp (mdifferentiable_smul _)
  bijective := h.bijective.comp (MulAction.bijective _)
  nodes := h.nodes
  toFun_apply z := by
    rw [PolarMap.smul_toFun, dilation_smul_coe, h.toFun_apply, dilation_smul_coe,
      eval_scaleRoots_eq, hQ, ← hs, Units.val_pow_eq_pow_val]
  mark := by
    rw [dilation_smul_infty]
    exact h.mark
  vector := by
    rw [curveDeriv_sphereInv_dilation h.mdifferentiable, h.vector]

private theorem map_mul_eq_dilation (b : ℂˣ) (q : OnePoint ℂ) :
    OnePoint.map ((b : ℂ) * ·) q = dilation b • q := by
  induction q using OnePoint.rec with
  | infty => exact (dilation_smul_infty b).symm
  | coe z => exact (dilation_smul_coe b z).symm

/-- **Scalars** at a node between two covers. -/
theorem IsNodeMap.smul {μ : Fin 2 → ℕ} {p q : ℂ[X]} {b c : ℂ} {P : PolarMap μ} {t : Fin 2 → ℂ}
    {j : Fin 2 → OnePoint ℂ → P.curve.carrier} (h : IsNodeMap p q b c P t j)
    (hp : p.natDegree = μ 0) (hq : q.natDegree = μ 1) {s : Fin 2 → ℂˣ} {u : ℂˣ}
    (hs : ∀ k, s k ^ μ k = u) : IsNodeMap (p.scaleRoots (s 0 : ℂ)) (q.scaleRoots (s 1 : ℂ))
      (s 0 * s 1 * b) (u * c) (u • P) (fun k => s k * t k)
        fun k x => j k (dilation (s k)⁻¹ • x) where
  mdifferentiable k := (h.mdifferentiable k).comp (mdifferentiable_smul _)
  injective k := (h.injective k).comp (MulAction.injective _)
  exists_apply_eq y := by
    obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
    exact ⟨k, dilation (s k) • x, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
  apply_eq_iff x y := by
    have hb : (s 0 * s 1 * b : ℂ) ≠ 0 ↔ b ≠ 0 := by simp
    rw [h.apply_eq_iff, hb]
    refine and_congr_right fun hb0 => ?_
    lift b to ℂˣ using isUnit_iff_ne_zero.2 hb0
    rw [← Units.val_mul, ← Units.val_mul, map_mul_eq_dilation, map_mul_eq_dilation,
      sphereInv_dilation, inv_inv, map_inv, inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_mul,
      ← map_mul, mul_right_comm]
  mem_nodePairs e := by
    have hb : (s 0 * s 1 * b : ℂ) = 0 ↔ b = 0 := by simp
    rw [hb, dilation_smul_coe, dilation_smul_coe, mul_zero, mul_zero]
    exact h.mem_nodePairs e
  toFun_left z hz := by
    have hs0 : (s 0 : ℂ) ^ μ 0 = u := by rw [← Units.val_pow_eq_pow_val, hs]
    have hs1 : (s 1 : ℂ) ^ μ 1 = u := by rw [← Units.val_pow_eq_pow_val, hs]
    rw [PolarMap.smul_toFun, dilation_smul_coe, h.toFun_left _ fun hb => mul_ne_zero
      (Units.ne_zero _) (hz (by simpa using hb)), dilation_smul_coe, eval_scaleRoots_eq,
      eval_scaleRoots_eq, hp, hq, hs0, hs1, mul_add, mul_add]
    congr 6
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    have := (s 0).ne_zero
    have := (s 1).ne_zero
    field_simp
  toFun_right z hz := by
    have hs0 : (s 0 : ℂ) ^ μ 0 = u := by rw [← Units.val_pow_eq_pow_val, hs]
    have hs1 : (s 1 : ℂ) ^ μ 1 = u := by rw [← Units.val_pow_eq_pow_val, hs]
    rw [PolarMap.smul_toFun, dilation_smul_coe, h.toFun_right _ fun hb => mul_ne_zero
      (Units.ne_zero _) (hz (by simpa using hb)), dilation_smul_coe, eval_scaleRoots_eq,
      eval_scaleRoots_eq, hp, hq, hs0, hs1, mul_add, mul_add]
    congr 6
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    have := (s 0).ne_zero
    have := (s 1).ne_zero
    field_simp
  mark k := by
    rw [dilation_smul_infty]
    exact h.mark k
  vector k := by
    rw [curveDeriv_sphereInv_dilation (h.mdifferentiable k), h.vector]

variable {g n : ℕ} {μ : Fin n → ℕ} {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  {f : C.carrier → ℂ} {k : Fin n → ℕ} {m : ℕ}

/-- Multiples of a function belong to the multiples of the vector. -/
theorem IsVertexFunction.smul {z : Fin n → C.carrier → ℂ} {c : ℂ} (h : IsVertexFunction C z x c f)
    (hk : ∀ i, k i * μ i = m) (s : ℂˣ) :
    IsVertexFunction C z (dilatePolar k s x) (s ^ m * c) fun y => s ^ m * f y where
  isPolarFunction := h.isPolarFunction.dilatePolar hk s
  sum_polarBranch := by
    rw [polarBranch_dilatePolar hk s.ne_zero, Multiset.sum_map_mul_left, Multiset.map_id',
      h.sum_polarBranch, Multiset.card_map]
    ring

/-- **Scalars** at a stable vertex. -/
theorem IsPolarJoin.smul {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
    {j : Fin n → OnePoint ℂ → P.curve.carrier} (h : IsPolarJoin C x f P t i j)
    (hk : ∀ i, k i * μ i = m) (s : ℂˣ) :
    IsPolarJoin C (dilatePolar k s x) (fun y => s ^ m * f y) (s ^ m • P) (fun l => s ^ k l * t l) i
      fun l z => j l (dilation (s ^ k l)⁻¹ • z) := by
  have : ContinuousConstSMul (GL (Fin 2) ℂ) (OnePoint ℂ) := ⟨OnePoint.continuous_gl_smul⟩
  have h0 (l : Fin n) : (dilatePolar k s x l).1 = 0 ↔ (x l).1 = 0 := by simp [dilatePolar]
  refine ⟨h.curve, fun l hl => ?_, ?_, fun y hy => ?_, fun l hl w => ?_, fun z => ?_,
    fun l hl => h.mark_curve l (mt (h0 l).2 hl), fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨h1, h2⟩ := h.sphere l ((h0 l).1 hl)
    exact ⟨h1.comp (mdifferentiable_smul _),
      h2.comp (Homeomorph.smul (dilation (s ^ k l)⁻¹)).isOpenEmbedding⟩
  · refine (congrArg Bijective (funext ?_)).mp (h.bijective.comp ((Equiv.refl C.carrier).sumCongr
      (Equiv.prodShear (Equiv.subtypeEquivRight h0) fun l =>
        MulAction.toPerm (dilation (s ^ k l)⁻¹))).bijective)
    rintro (y | y) <;> rfl
  · rw [PolarMap.smul_toFun, h.apply_curve y fun l hl => hy l (mt (h0 l).1 hl), dilation_smul_coe,
      Units.val_pow_eq_pow_val]
  · have h1 := h.apply_sphere l ((h0 l).1 hl) (((s ^ k l)⁻¹ : ℂˣ) * w)
    rw [PolarMap.smul_toFun, dilation_smul_coe, h1, dilation_smul_coe, polarPolynomial_dilatePolar,
      ← Units.val_pow_eq_pow_val, eval_scaleRoots_eq, natDegree_polarPolynomial, mul_add,
      ← Units.val_pow_eq_pow_val, ← pow_mul, hk, ← Units.val_pow_eq_pow_val s m]
  · refine (h.mem_nodePairs z).trans (or_congr Iff.rfl (exists_congr fun l =>
      and_congr (h0 l).symm ?_))
    rw [dilation_smul_coe, mul_zero]
    rfl
  · rw [dilation_smul_infty]
    exact h.mark_sphere l ((h0 l).1 hl)
  · rw [h.vector_curve l (mt (h0 l).2 hl)]
    exact ((curveDeriv i (C.mark l)).map_smul ((s : ℂ) ^ k l) _).symm
  · rw [curveDeriv_sphereInv_dilation (h.sphere l ((h0 l).1 hl)).1,
      h.vector_sphere l ((h0 l).1 hl), Units.val_pow_eq_pow_val]

namespace VertexModel

variable {r N l : ℕ} {μ : Fin l → ℕ}

/-- **The scalars act on the polar maps** of a chart: if `P` belongs to the vector `x`, then the
multiple of `P` by `s ^ m` belongs to `s x`. -/
def IsHomogeneous (X : VertexModel g n m r μ) : Prop :=
  ∀ ⦃x P t⦄, X.IsMap x P t → ∀ s : ℂˣ, X.IsMap ((s : ℂ) • x) (s ^ m • P) fun i =>
    s ^ (m / μ i) * t i

/-- New labels of the poles. -/
theorem IsHomogeneous.reindex {l' : ℕ} {μ' : Fin l' → ℕ} {X : VertexModel g n m r μ}
    (hX : X.IsHomogeneous) (σ : Fin l' ≃ Fin l) (hμ : ∀ i, μ (σ i) = μ' i) :
    (X.reindex σ hμ).IsHomogeneous := fun x P t h s => by
  refine (congrArg (X.IsMap _ _) (funext fun i => ?_)).mp (hX h s)
  change _ = (s : ℂ) ^ (m / μ' (σ.symm i)) * _
  rw [← hμ, σ.apply_symm_apply]

/-- The scalars act at a stable vertex. -/
theorem isHomogeneous_stable {μ k : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
    (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i)
    (hm : 0 < m) (hk : ∀ i, k i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i) :
    (stable hg hz hN hμ hm hk hr).IsHomogeneous := by
  rintro _ P t ⟨C, x, f, i, j, rfl, hf, hP⟩ s
  have h (i : Fin n) : m / μ i = k i := Nat.div_eq_of_eq_mul_left (hμ i) (hk i).symm
  simp only [h]
  exact ⟨C, _, _, i, _, rfl, hf.smul hk s, hP.smul hk s⟩

/-- The scalars act at the end of one cover. -/
theorem isHomogeneous_cover {μ : Fin 1 → ℕ} {k : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : k * μ 0 = m) (hr : r = μ 0 - 1) : (cover hg hn hm hk hr).IsHomogeneous := by
  rintro x P t ⟨j, hP⟩ s
  obtain ⟨C, x, rfl⟩ := x.exists_mk
  have hμ : 0 < μ 0 := Nat.pos_of_mul_pos_left (hk ▸ hm)
  have h (i : Fin 1) : m / μ i = k := by
    rw [Subsingleton.elim i 0]
    exact Nat.div_eq_of_eq_mul_left hμ hk.symm
  simp only [h]
  have h1 := hP.smul (natDegree_centredPolynomial _) (s := s ^ k) (u := s ^ m)
    (by rw [← pow_mul, hk])
  rw [scaleRoots_centredPolynomial] at h1
  simp only [Units.val_pow_eq_pow_val, ← pow_mul] at h1
  exact ⟨_, h1⟩

/-- The scalars act at a node between two covers. -/
theorem isHomogeneous_node {μ : Fin 2 → ℕ} {k l : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : k * μ 0 = m) (hl : l * μ 1 = m) (hr : r = μ 0 + μ 1) :
    (node hg hn hm hk hl hr).IsHomogeneous := by
  rintro x P t ⟨j, hP⟩ s
  obtain ⟨C, x, rfl⟩ := x.exists_mk
  have h : ∀ i, m / μ i = ![k, l] i := Fin.forall_fin_two.2
    ⟨Nat.div_eq_of_eq_mul_left (Nat.pos_of_mul_pos_left (hk ▸ hm)) hk.symm,
      Nat.div_eq_of_eq_mul_left (Nat.pos_of_mul_pos_left (hl ▸ hm)) hl.symm⟩
  have h1 := hP.smul (natDegree_polarPolynomial _) (natDegree_polarPolynomial _)
    (s := fun i => s ^ ![k, l] i) (u := s ^ m)
    (Fin.forall_fin_two.2 ⟨by simp [← pow_mul, hk], by simp [← pow_mul, hl]⟩)
  rw [scaleRoots_polarPolynomial, scaleRoots_polarPolynomial] at h1
  simp only [h]
  simp only [Units.val_pow_eq_pow_val, ← pow_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← pow_add] at h1
  exact ⟨_, h1⟩

end VertexModel

end GromovWitten
