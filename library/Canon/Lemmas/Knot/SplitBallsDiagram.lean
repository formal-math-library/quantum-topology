/-
A link with its components in disjoint balls has a diagram without crossings between components.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Sphere

/-!
# Diagrams of links whose components lie in disjoint balls

Let every component of a link of `ℝ³` lie in a ball of its own, the balls being disjoint.
Shrinking each component towards the centre of its ball is an isotopy, and after it the vertical
projection along a suitable regular direction separates the components.  So the link has a plane
diagram in which different curves do not meet, and a code in which every crossing is a crossing
of a component with itself.

## Main results

* `Knot.Link.exists_isotopic_separated_projection`: the plane diagram.
* `Diagram.PD.exists_unmixed_code_of_balls`: the code, for a link of the 3-sphere that is isotopic
  to such a link.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- A point and a direction which are not parallel, as seen by two of the three coordinate
minors. -/
private def NotParallel (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  z.1 0 * z.2 2 - z.1 2 * z.2 0 ≠ 0 ∨ z.1 1 * z.2 2 - z.1 2 * z.2 1 ≠ 0

/-- The directions parallel to none of the given ones form an open set. -/
private theorem isOpen_notParallel : IsOpen {z | NotParallel z} := by
  have hc : ∀ k : Fin 3, Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      z.1 k := fun k => (RegularProjection.coord k).continuous.comp continuous_fst
  have hd : ∀ k : Fin 3, Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      z.2 k := fun k => (RegularProjection.coord k).continuous.comp continuous_snd
  exact (isOpen_ne_fun (((hc 0).mul (hd 2)).sub ((hc 2).mul (hd 0))) continuous_const).union
    (isOpen_ne_fun (((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))) continuous_const)

/-- Some direction is parallel to none of finitely many nonzero vectors. -/
private theorem exists_notParallel {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v 2 = 1 ∧ ∀ k, x k ≠ 0 → NotParallel (x k, v) := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun k => x k 0 / x k 2)
  refine ⟨!₂[a, a ^ 2, 1], by simp, fun k hk => ?_⟩
  by_cases h2 : x k 2 = 0
  · have h01 : x k 0 ≠ 0 ∨ x k 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (by ext l; fin_cases l <;> simp [h.1, h.2, h2])
    rcases h01 with h | h
    · exact Or.inl (by simp [h2, h])
    · exact Or.inr (by simp [h2, h])
  · refine Or.inl fun h => ha (Finset.mem_image.2 ⟨k, Finset.mem_univ k, ?_⟩)
    simp at h
    field_simp
    linarith

/-- **A link in disjoint balls has a separated projection.**  If every component of a link lies
in a ball of its own and the balls are disjoint, the link is isotopic to a link with a plane
diagram in which different curves do not meet. -/
theorem exists_isotopic_separated_projection
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j)))
    (hmem : ∀ i t, L i t ∈ closedBall (p i) (r i)) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), L.IsotopicB L' ∧ D.IsProjectionOf L' ∧
      ∀ i j s t, D i s = D j t → i = j := by
  classical
  have hp : ∀ i j, i ≠ j → p i - p j ≠ 0 := fun i j hij h => by
    have hr : ∀ k, p k ∈ closedBall (p k) (r k) := fun k =>
      mem_closedBall_self (nonempty_closedBall.1 ⟨_, hmem k 0⟩)
    exact Set.disjoint_left.1 (hdisj hij) (hr i) (sub_eq_zero.1 h ▸ hr j)
  obtain ⟨v₀, hv₀2, hv₀⟩ := exists_notParallel fun z : Fin n × Fin n => p z.1 - p z.2
  -- points and directions close to a centre difference and to `v₀` are not parallel
  have hev : ∀ᶠ z in nhds (0 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      ∀ i j : Fin n, i ≠ j → NotParallel ((p i - p j, v₀) + z) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun z h => absurd hij h
    · have ht : Filter.Tendsto (fun z => (p i - p j, v₀) + z)
          (nhds (0 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
          (nhds (p i - p j, v₀)) := by
        simpa using (continuous_const_add (p i - p j, v₀)).tendsto 0
      exact (ht.eventually (isOpen_notParallel.mem_nhds (hv₀ (i, j) (hp i j hij)))).mono
        fun z hz _ => hz
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  set S : ℝ := (∑ i, |r i|) + 1 with hS
  have hS0 : 0 < S := by positivity
  have hrS : ∀ i, |r i| ≤ S := fun i =>
    (Finset.single_le_sum (f := fun i => |r i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (by linarith)
  set ε : ℝ := min 1 (δ / (4 * S)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hεS : ε * (2 * S) < δ := by
    have h1 : ε * (4 * S) ≤ δ := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith
  -- shrink every component towards the centre of its ball
  let Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    p i + (1 - u * (1 - ε)) • (L i t - p i)
  have hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ε ≤ 1 - u * (1 - ε) ∧ 1 - u * (1 - ε) ≤ 1 := by
    intro u hu
    have h1 : ε ≤ 1 := min_le_left _ _
    constructor <;> nlinarith [hu.1, hu.2]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t
    have hd : HasDerivAt (L i) (deriv (L i) t) t :=
      (((L.contDiff i).differentiable (by simp)) t).hasDerivAt
    have h : HasDerivAt (fun t => p i + (1 - u * (1 - ε)) • (L i t - p i))
        ((1 - u * (1 - ε)) • deriv (L i) t) t :=
      ((hd.sub_const (p i)).const_smul (1 - u * (1 - ε))).const_add (p i)
    change deriv (fun t => p i + (1 - u * (1 - ε)) • (L i t - p i)) t ≠ 0
    rw [h.deriv]
    exact smul_ne_zero (hε0.trans_le (hρ u hu).1).ne' (L.deriv_ne_zero i t)
  have hball : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, Γ u i t ∈ closedBall (p i) (r i) := by
    intro u hu i t
    have h := mem_closedBall.1 (hmem i t)
    rw [dist_eq_norm] at h
    rw [mem_closedBall, dist_eq_norm]
    simp only [Γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hε0.trans_le (hρ u hu).1)]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hρ u hu).2) h
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    by_cases hij : i = j
    · subst hij
      have h' : L i s - p i = L i t - p i :=
        smul_right_injective _ (hε0.trans_le (hρ u hu).1).ne' (add_left_cancel h)
      exact L.injective (sub_left_inj.1 h')
    · exact absurd (hball u hu j t) (Set.disjoint_left.1 (hdisj hij) (h ▸ hball u hu i s))
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ]
    rw [L.periodic i t]
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
      (((L.contDiff i).comp contDiff_snd).sub contDiff_const))
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    ofContDiff (Γ 1) (fun i => (hsmooth i).comp (contDiff_const.prodMk contDiff_id)) (hper 1)
      (hderiv 1 h01) (hinj 1 h01)
  have hiso₁ : L.IsotopicB L₁ :=
    isotopic_of_curveFamily L L₁ Γ hsmooth (fun u _ => hper u) hderiv hinj
      (fun i t => by simp [Γ]) fun i t => rfl
  have hL₁ : ∀ i s, ‖L₁ i s - p i‖ ≤ ε * S := fun i s => by
    have h := mem_closedBall.1 (hmem i s)
    rw [dist_eq_norm] at h
    change ‖Γ 1 i s - p i‖ ≤ _
    simp only [Γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, one_mul, sub_sub_cancel,
      abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left (h.trans ((le_abs_self _).trans (hrS i))) hε0.le
  -- project along a regular direction close to `v₀`
  have hopen : IsOpen (ball v₀ δ ∩ {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0}) :=
    isOpen_ball.inter (isOpen_ne_fun (RegularProjection.coord 2).continuous continuous_const)
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := (RegularProjection.dense_regular_directions (γ := fun i => L₁ i)
    fun i => (L₁.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)).inter_open_nonempty _ hopen
      ⟨v₀, mem_ball_self hδ, by simp [hv₀2]⟩
  obtain ⟨L', hiso, happ, h1, h2, h3⟩ :=
    RegularProjection.exists_isotopic_shear_regular L₁ hv.2 hv1 hv2 hv3
  refine ⟨L', Diagram.PlaneDiagram.ofLink L' h1 h2 h3, hiso₁.trans hiso,
    Diagram.PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3, fun i j s t h => ?_⟩
  by_contra hij
  change Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) at h
  rw [happ, happ] at h
  have hpar := RegularProjection.sub_eq_smul_of_vertProj_shear_eq hv.2 h
  have hnear : dist ((L₁ i s - L₁ j t - (p i - p j), v - v₀) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 0 < δ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    refine ⟨?_, ?_⟩
    · show ‖L₁ i s - L₁ j t - (p i - p j)‖ < δ
      rw [show L₁ i s - L₁ j t - (p i - p j) = (L₁ i s - p i) - (L₁ j t - p j) by abel]
      linarith [norm_sub_le (L₁ i s - p i) (L₁ j t - p j), hL₁ i s, hL₁ j t, hεS]
    · show ‖v - v₀‖ < δ
      rw [← dist_eq_norm]
      exact hv.1
  have key := hδ' hnear i j hij
  rw [show ((p i - p j, v₀) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) +
      (L₁ i s - L₁ j t - (p i - p j), v - v₀) = (L₁ i s - L₁ j t, v) by
    ext1 <;> simp] at key
  rw [hpar] at key
  rcases key with k | k <;> exact k (by simp; ring)

end Link

end Knot

namespace Diagram

namespace PD

/-- **An unmixed code of a split link.**  A link of the 3-sphere that is isotopic to a link of
`ℝ³` with its components in disjoint balls, the `i`-th isotopic to the knot `k i`, has a code,
numbered as the link, in which every crossing is a crossing of a component with itself; the
components of the plane diagram it is read off are diagrams of knots isotopic to the `k i`. -/
theorem exists_unmixed_code_of_balls {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k : Fin n → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (p : Fin n → EuclideanSpace ℝ (Fin 3))
      (r : Fin n → ℝ), K.IsotopicB L.toSphere ∧
        Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
        ∀ i, (L.component i).toSphere.IsotopicB (k i) ∧ ∀ t, L i t ∈ closedBall (p i) (r i)) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsProjectionOf L ∧ P.IsMarking o D comp par ∧
      (∀ d, e (P.componentOf d) = comp d) ∧ (∀ i j s t, D i s = D j t → i = j) ∧
      (∀ c, P.overComponent c = P.underComponent c) ∧
      ∀ i, (L.component i).toSphere.IsotopicB (k i) := by
  obtain ⟨L, p, r, hK, hdisj, hk⟩ := h
  obtain ⟨L', D, hiso, hproj, hsep⟩ :=
    L.exists_isotopic_separated_projection p r hdisj fun i t => (hk i).2 t
  obtain ⟨P, o, comp, par, hm⟩ := exists_presents D
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  refine ⟨P, o, e, L', D, comp, par, hK.trans hiso.toSphere, hproj, hm, he, hsep, fun c => ?_,
    fun i => (hiso.component i).symm.toSphere.trans (hk i).1⟩
  have hc : P.componentOf (c, 1) = P.componentOf (c, 0) := by
    apply e.injective
    rw [he, he]
    exact (hsep _ _ _ _ (hm.2.1 c).1).symm
  unfold overComponent underComponent
  cases P.oddOver c
  · simp only [Bool.false_eq_true, if_false, hc]
  · simp only [if_true, hc]

end PD

end Diagram
