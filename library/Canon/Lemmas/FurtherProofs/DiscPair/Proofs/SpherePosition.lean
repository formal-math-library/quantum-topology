/-
Links whose diagrams are isotopic on the sphere are carried to one another over the sphere.
-/
import Canon.Lemmas.Diagram.SphereKit
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RadialInversion
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.UprightFamily

/-!
# Two drawings of one link over the sphere

The diagrams of two links are isotopic on the sphere.  Then a homeomorphism of the three-sphere
carries one link to the other and lies, over the parts of the plane that matter, over a
homeomorphism of the two-sphere that carries one diagram to the other.
-/

noncomputable section

open Set Function Topology Diagram
open scoped ContDiff Manifold

namespace FurtherProofs.DiscPair

/-- The point of space over `x` at the height `a`. -/
def overPoint (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, a]

theorem vertProj_overPoint (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    vertProj (overPoint x a) = x := by
  ext k
  fin_cases k <;> simp [vertProj, overPoint]

theorem overPoint_two (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) : overPoint x a 2 = a := by
  simp [overPoint]

theorem contDiff_overPoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → EuclideanSpace ℝ (Fin 2)} {a : V → ℝ} (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun x => overPoint (f x) (a x) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  exacts [(contDiff_euclidean.1 hf) 0, (contDiff_euclidean.1 hf) 1, ha]

/-- **Levelling.**  Over the diagram of the link `L` stands another link, in which the same strands
pass over.  A homeomorphism over the plane carries it to `L`. -/
theorem exists_levelling {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {z : Fin n → ℝ → ℝ}
    (hz : ∀ i, ContDiff ℝ ∞ (z i)) (hper : ∀ i, Periodic (z i) (2 * Real.pi))
    (hover : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (D.IsOver i s ↔ z j t < z i s)) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (θ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (φ : Fin n → ℝ → ℝ),
      (∀ i, IsCircleReparam (φ i)) ∧ (∀ x, vertProj (G x) = θ (vertProj x)) ∧
        ∀ i t, G (overPoint (D i t) (z i t)) = L i (φ i t) := by
  set c : ℝ → ℝ := Real.smoothTransition with hc
  have hc0 : ∀ u, 0 ≤ c u := Real.smoothTransition.nonneg
  have hc1 : ∀ u, c u ≤ 1 := Real.smoothTransition.le_one
  set w : ℝ → Fin n → ℝ → ℝ := fun u i t => (1 - c u) * z i t + c u * L i t 2 with hw
  have hL2 : ∀ i, ContDiff ℝ ∞ fun t => L i t 2 := fun i =>
    (contDiff_euclidean.1 (L.contDiff i)) 2
  have hwc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 i p.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h1).mul ((hz i).comp contDiff_snd)).add
      (h1.mul ((hL2 i).comp contDiff_snd))
  have hγ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => overPoint (D i p.2) (w p.1 i p.2) := fun i =>
    contDiff_overPoint ((D.contDiff i).comp contDiff_snd) (hwc i)
  have horder : ∀ u i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ w u j t < w u i s) := by
    intro u i j s t h hne
    have key : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → D.IsOver i s →
        w u j t < w u i s := by
      intro i j s t h hne ho
      have h1 := (hover i j s t h hne).1 ho
      have h2 := (hD.2 i j s t h hne).1 ho
      simp only [hw]
      nlinarith [hc0 u, hc1 u, mul_nonneg (hc0 u) (sub_nonneg.2 h2.le),
        mul_nonneg (sub_nonneg.2 (hc1 u)) (sub_nonneg.2 h1.le)]
    refine ⟨key i j s t h hne, fun hlt => ?_⟩
    by_contra ho
    have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
    exact lt_asymm hlt (key j i t s h.symm hne' ((D.isOver_xor' j i t s h.symm hne').2 ho))
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (fun i t => overPoint (D i t) (w u i t))
      (fun i => (hγ i).comp (contDiff_const.prodMk contDiff_id))
      (fun i t => by
        have h1 : D i (t + 2 * Real.pi) = D i t := D.periodic' i t
        have h2 : w u i (t + 2 * Real.pi) = w u i t := by
          simp only [hw]
          rw [hper i t, L.periodic i t]
        simp only [h1, h2])
      (fun i t h0 => by
        have h1 : ContDiff ℝ ∞ fun t => overPoint (D i t) (w u i t) :=
          (hγ i).comp (contDiff_const.prodMk contDiff_id)
        have h2 := ((contDiff_vertProj.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (h1.differentiable (by simp) t).hasDerivAt).deriv
        rw [h0, map_zero] at h2
        refine D.deriv_ne_zero' i t (Eq.trans ?_ h2)
        congr 1
        exact funext fun t => (vertProj_overPoint _ _).symm)
      (fun i j s t h => by
        by_contra hne
        have h1 := congrArg vertProj h
        rw [vertProj_overPoint, vertProj_overPoint] at h1
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        simp only [overPoint_two] at h2
        have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
        by_cases ho : D.IsOver i s
        · exact ((horder u i j s t h1 hne).1 ho).ne' h2
        · exact ((horder u j i t s h1.symm hne').1
            ((D.isOver_xor' j i t s h1.symm hne').2 ho)).ne h2)
  have hF : ∀ u i t, F u i t = overPoint (D i t) (w u i t) := fun u i t => rfl
  obtain ⟨G, θ, φ, C, -, -, h⟩ := isCarried_of_isProjectionOf F hγ fun u _ =>
    ⟨D, fun i t => (vertProj_overPoint _ _).symm, fun i j s t h hne => by
      rw [hF, hF, overPoint_two, overPoint_two]
      exact horder u i j s t h hne⟩
  obtain ⟨-, h1, h2, h3⟩ := h 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨G 1, θ 1, φ 1, h2, h1, fun i t => ?_⟩
  have e0 : F 0 i t = overPoint (D i t) (z i t) := by
    rw [hF]
    simp [hw, hc, Real.smoothTransition.zero]
  have e1 : F 1 i (φ 1 i t) = L i (φ 1 i t) := by
    refine eq_of_vertProj_eq_of_height_eq ?_ ?_
    · rw [hF, vertProj_overPoint]
      exact hD.1 _ _
    · rw [hF, overPoint_two]
      simp [hw, hc, Real.smoothTransition.one]
  rw [← e0, h3, e1]

/-- The plane is embedded in the sphere. -/
theorem isEmbedding_toTwoSphere : IsEmbedding toTwoSphere := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ
      {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
        (y : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} :=
    { toFun := fun x => ⟨toTwoSphere x, toTwoSphere_two_ne_one x⟩
      invFun := fun y => twoSphereProj y.1.1
      left_inv := twoSphereProj_toTwoSphere
      right_inv := fun y => Subtype.ext (toTwoSphere_twoSphereProj y.1 y.2)
      continuous_toFun := contMDiff_toTwoSphere.continuous.subtype_mk _
      continuous_invFun := continuous_iff_continuousAt.2 fun y =>
        ContinuousAt.comp (g := twoSphereProj) (contDiffAt_twoSphereProj y.2).continuousAt
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt }
  exact (IsEmbedding.subtypeVal.comp e.isEmbedding :)

/-- The pole of the two-sphere. -/
def twoPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

theorem range_toTwoSphere : range toTwoSphere = {twoPole}ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ h
    refine toTwoSphere_two_ne_one x ?_
    rw [mem_singleton_iff.1 h]
    simp [twoPole]
  · intro h
    refine ⟨twoSphereProj y, toTwoSphere_twoSphereProj y fun h2 => h ?_⟩
    have h3 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h2] at h3
    have h0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
    have h1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
    refine mem_singleton_iff.2 (Subtype.ext ?_)
    ext k
    fin_cases k
    exacts [by simpa [twoPole] using h0, by simpa [twoPole] using h1, by simpa [twoPole] using h2]

/-- **A sphere isotopy of diagrams** is a homeomorphism of the plane with a point at infinity that
carries one diagram to the other. -/
theorem exists_onePoint_of_sphereIsotopic {n : ℕ} {D D' : PlaneDiagram n}
    (h : D.SphereIsotopic D') :
    ∃ (S : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)))
      (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ), (∀ i, IsCircleReparam (φ i)) ∧
      (∀ i t, S (D (σ i) (φ i t)) = D' i t) ∧
      ∀ i t, D'.IsOver i t ↔ D.IsOver (σ i) (φ i t) := by
  obtain ⟨σ, φ, hφ, ⟨-, -, ψ, -, -, hψ⟩, hover⟩ := h
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq twoPole toTwoSphere isEmbedding_toTwoSphere
    range_toTwoSphere
  refine ⟨(e.trans (ψ 1).toHomeomorph).trans e.symm, σ, φ, hφ, fun i t => ?_, hover⟩
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), e x = toTwoSphere x := fun x =>
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ _
  change e.symm (ψ 1 (e _)) = _
  rw [Homeomorph.symm_apply_eq, h1, h1]
  exact congrFun hψ (i, t)

theorem vertProj_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (a • x) = a • vertProj x := by
  ext k
  fin_cases k <;> simp [vertProj]

theorem norm_sq_eq_vertProj (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = ‖vertProj x‖ ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp [vertProj]

/-- The square of the norm of the plane. -/
theorem isGauge_plane : IsGauge fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2 where
  continuous := by fun_prop
  map_smul a v := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  le v := by linarith [sq_nonneg ‖v‖]
  ge v := le_rfl

/-- A function whose inversion stands over the inversion of the plane at small heights. -/
theorem isGauge_space :
    IsGauge fun x : EuclideanSpace ℝ (Fin 3) => max (‖vertProj x‖ ^ 2) (‖x‖ ^ 2 / 2) where
  continuous := by
    have := continuous_vertProj
    fun_prop
  map_smul a v := by
    rw [vertProj_smul, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_div_assoc, mul_max_of_nonneg _ _ (sq_nonneg a)]
  le v := le_max_right _ _
  ge v := max_le (by linarith [norm_sq_eq_vertProj v, sq_nonneg (v 2)])
    (by linarith [sq_nonneg ‖v‖])

/-- The homeomorphism of space that carries the vertical line over `p` to the one over the origin
and multiplies the heights by `ε`. -/
def shrink (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : ε ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := overPoint (vertProj x - p) (ε * x 2)
  invFun x := overPoint (vertProj x + p) (ε⁻¹ * x 2)
  left_inv x := eq_of_vertProj_eq_of_height_eq (by simp [vertProj_overPoint])
    (by simp [overPoint_two, hε])
  right_inv x := eq_of_vertProj_eq_of_height_eq (by simp [vertProj_overPoint])
    (by simp [overPoint_two, hε])
  continuous_toFun := (contDiff_overPoint (contDiff_vertProj.sub contDiff_const)
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).continuous
  continuous_invFun := (contDiff_overPoint (contDiff_vertProj.add contDiff_const)
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).continuous

/-- **Over the plane after a sphere isotopy.**  A homeomorphism `S` of the plane with a point at
infinity carries the diagram `D` of the link `L` to the diagram `D'`.  Off a region `U`, which the
diagram `D` does not meet and which `S` makes a neighbourhood of infinity, and up to the height
`M`, a homeomorphism of space with a point at infinity lies over `S`. -/
theorem exists_over_sphere {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D D' : PlaneDiagram n} (hD : ∀ i t, D i t = vertProj (L i t))
    (S : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)))
    {σ : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (hS : ∀ i t, S (D (σ i) (φ i t)) = D' i t) (M : ℝ) :
    ∃ (β : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3)))
      (U : Set (OnePoint (EuclideanSpace ℝ (Fin 2)))) (z : Fin n → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (z i)) ∧ (∀ i, Periodic (z i) (2 * Real.pi)) ∧
      (∀ i j s t, D' i s = D' j t →
        (z j t < z i s ↔ L (σ j) (φ j t) 2 < L (σ i) (φ i s) 2)) ∧
      (∀ i t, β (L (σ i) (φ i t)) = overPoint (D' i t) (z i t)) ∧
      IsPreconnected U ∧ S.symm OnePoint.infty ∈ U ∧
      (∀ i t, (D i t : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), |x 2| ≤ M →
        (vertProj x : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U →
        ∃ y : EuclideanSpace ℝ (Fin 3), β x = y ∧ S (vertProj x) = vertProj y := by
  have hL2 : ∀ i, ContDiff ℝ ∞ fun t => L (σ i) (φ i t) 2 := fun i =>
    ((contDiff_euclidean.1 (L.contDiff (σ i))) 2).comp (hφ i).1
  have hLper : ∀ i t, L (σ i) (φ i (t + 2 * Real.pi)) = L (σ i) (φ i t) := fun i t => by
    rw [(hφ i).2.1, L.periodic]
  generalize hp : S.symm OnePoint.infty = p
  have hp' : S p = OnePoint.infty := by rw [← hp, S.apply_symm_apply]
  induction p with
  | infty =>
    obtain ⟨s, hs⟩ := exists_homeomorph_of_infty S hp'
    refine ⟨(planeLift s).onePointCongr, {OnePoint.infty}, fun i t => L (σ i) (φ i t) 2, hL2,
      fun i t => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (hLper i t),
      fun _ _ _ _ _ => Iff.rfl, fun i t => ?_,
      isPreconnected_singleton, rfl, fun i t => OnePoint.coe_ne_infty _, fun x _ _ => ?_⟩
    · refine congrArg OnePoint.some ?_
      refine eq_of_vertProj_eq_of_height_eq ?_ ?_
      · rw [planeLift_apply, vertProj_liftPlane, vertProj_overPoint, ← hD]
        exact OnePoint.coe_injective ((hs _).symm.trans (hS i t))
      · rw [planeLift_apply, liftPlane_apply_two, overPoint_two]
    · refine ⟨planeLift s x, rfl, ?_⟩
      rw [planeLift_apply, vertProj_liftPlane, hs]
  | coe p =>
    -- the diagram stays away from `p`
    have hK : IsCompact (⋃ i, range (D i)) :=
      Knot.isCompact_iUnion_range_of_periodic (fun i => (D.contDiff' i).continuous) D.periodic'
    have hpK : p ∉ ⋃ i, range (D i) := by
      intro h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      obtain ⟨j, rfl⟩ := σ.surjective i
      obtain ⟨u, rfl⟩ := (hφ j).surjective t
      exact OnePoint.coe_ne_infty _ ((hS j u).symm.trans hp')
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl p hpK
    have hDr : ∀ i t, r ≤ ‖D i t - p‖ := fun i t => by
      by_contra h
      rw [not_le, ← dist_eq_norm] at h
      exact hball h (mem_iUnion.2 ⟨i, mem_range_self t⟩)
    -- the heights of the link
    obtain ⟨B, hB⟩ := (Knot.isCompact_iUnion_range_of_periodic
      (fun i => (L.contDiff i).continuous) L.periodic).isBounded.exists_norm_le
    have hLB : ∀ i t, |L i t 2| ≤ B := fun i t =>
      (PiLp.norm_apply_le _ _).trans (hB _ (mem_iUnion.2 ⟨i, mem_range_self t⟩))
    set ε : ℝ := r / (|M| + |B| + 1) with hε
    have hεpos : 0 < ε := by positivity
    have hεle : ∀ a : ℝ, |a| ≤ |M| ∨ |a| ≤ |B| → |ε * a| ≤ r := by
      intro a ha
      have h1 : |a| ≤ |M| + |B| + 1 := by
        rcases ha with h | h <;> linarith [abs_nonneg M, abs_nonneg B]
      rw [abs_mul, abs_of_pos hεpos, hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 hr.le
    -- the inversion at `p`
    let k : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)) :=
      (Homeomorph.subRight p).onePointCongr.trans (inversion isGauge_plane)
    have hk : ∀ x ≠ p, k x = (((‖x - p‖ ^ 2)⁻¹ • (x - p) : EuclideanSpace ℝ (Fin 2)) :
        OnePoint (EuclideanSpace ℝ (Fin 2))) := fun x hx =>
      inversionMap_coe (N := fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) (sub_ne_zero.2 hx)
    have hkp : k p = OnePoint.infty := by
      have h1 : k p = inversionMap (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2)
        ((p - p : EuclideanSpace ℝ (Fin 2)) : OnePoint (EuclideanSpace ℝ (Fin 2))) := rfl
      rw [h1, sub_self, inversionMap_zero]
    obtain ⟨s, hs⟩ := exists_homeomorph_of_infty (k.symm.trans S) (by
      rw [Homeomorph.trans_apply, k.symm_apply_eq.2 hkp.symm, hp'])
    have hs' : ∀ x ≠ p, S x = s ((‖x - p‖ ^ 2)⁻¹ • (x - p)) := fun x hx => by
      rw [← hs, ← hk x hx, Homeomorph.trans_apply, k.symm_apply_apply]
    let β : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3)) :=
      ((shrink p hεpos.ne').onePointCongr.trans (inversion isGauge_space)).trans
        (planeLift s).onePointCongr
    -- over the points away from `p`
    have hβ : ∀ x : EuclideanSpace ℝ (Fin 3), r ≤ ‖vertProj x - p‖ → |ε * x 2| ≤ r →
        ∃ y : EuclideanSpace ℝ (Fin 3), β x = y ∧ S (vertProj x) = vertProj y ∧
          y 2 = ε * x 2 / ‖vertProj x - p‖ ^ 2 := by
      intro x hx hx2
      have hne : vertProj x ≠ p := fun h => by
        rw [h, sub_self, norm_zero] at hx
        exact absurd hr (not_lt.2 hx)
      set y : EuclideanSpace ℝ (Fin 3) := overPoint (vertProj x - p) (ε * x 2) with hy
      have hyp : vertProj y = vertProj x - p := vertProj_overPoint _ _
      have hy2 : y 2 = ε * x 2 := overPoint_two _ _
      have hy0 : y ≠ 0 := fun h => by
        rw [h] at hyp
        have h0 : vertProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          ext k
          fin_cases k <;> simp [vertProj]
        rw [h0] at hyp
        exact hne (sub_eq_zero.1 hyp.symm)
      have hmax : max (‖vertProj y‖ ^ 2) (‖y‖ ^ 2 / 2) = ‖vertProj x - p‖ ^ 2 := by
        rw [norm_sq_eq_vertProj y, hyp, hy2]
        refine max_eq_left ?_
        have := sq_le_sq' (by linarith [neg_abs_le (ε * x 2)])
          ((le_abs_self (ε * x 2)).trans (hx2.trans hx))
        linarith
      refine ⟨planeLift s ((‖vertProj x - p‖ ^ 2)⁻¹ • y), ?_, ?_, ?_⟩
      · have h1 := inversionMap_coe
          (N := fun x : EuclideanSpace ℝ (Fin 3) => max (‖vertProj x‖ ^ 2) (‖x‖ ^ 2 / 2)) hy0
        simp only [hmax] at h1
        exact congrArg (planeLift s).onePointCongr h1
      · rw [planeLift_apply, vertProj_liftPlane, vertProj_smul, hyp, hs' _ hne]
      · rw [planeLift_apply, liftPlane_apply_two, PiLp.smul_apply, hy2, smul_eq_mul,
          inv_mul_eq_div]
    refine ⟨β, OnePoint.some '' Metric.ball p r,
      fun i t => ε * L (σ i) (φ i t) 2 / ‖D (σ i) (φ i t) - p‖ ^ 2, fun i => ?_, fun i t => ?_,
      fun i j s t h => ?_, fun i t => ?_, ?_, ⟨p, Metric.mem_ball_self hr, rfl⟩, ?_,
      fun x hx hxU => ?_⟩
    · refine (contDiff_const.mul (hL2 i)).div
        ((((D.contDiff' (σ i)).comp (hφ i).1).sub contDiff_const).norm_sq ℝ) fun t => ?_
      exact pow_ne_zero 2 (hr.trans_le (hDr _ _)).ne'
    · simp only
      rw [hLper, (hφ i).2.1, D.periodic' (σ i)]
    · have h1 : D (σ i) (φ i s) = D (σ j) (φ j t) :=
        OnePoint.coe_injective (S.injective (by rw [hS, hS, h]))
      simp only [h1]
      rw [div_lt_div_iff_of_pos_right (pow_pos (hr.trans_le (hDr _ _)) 2),
        mul_lt_mul_iff_right₀ hεpos]
    · obtain ⟨y, h1, h2, h3⟩ := hβ (L (σ i) (φ i t)) (by rw [← hD]; exact hDr _ _)
        (hεle _ (.inr ((hLB _ _).trans (le_abs_self B))))
      rw [h1]
      rw [← hD, hS] at h2
      refine congrArg OnePoint.some (eq_of_vertProj_eq_of_height_eq ?_ ?_)
      · rw [vertProj_overPoint]
        exact (OnePoint.coe_injective h2).symm
      · rw [overPoint_two, h3, ← hD]
    · exact (convex_ball p r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    · rintro i t ⟨x, hx, h⟩
      rw [OnePoint.coe_injective h, Metric.mem_ball, dist_eq_norm] at hx
      exact absurd hx (not_lt.2 (hDr i t))
    · obtain ⟨y, h1, h2, -⟩ := hβ x (by
        by_contra h
        rw [not_le, ← dist_eq_norm] at h
        exact hxU ⟨_, h, rfl⟩) (hεle _ (.inl (hx.trans (le_abs_self M))))
      exact ⟨y, h1, h2⟩

/-- **Two drawings of one link over the sphere.**  If the diagrams `D` and `D'` of two links are
isotopic on the sphere, a homeomorphism of space with a point at infinity carries one link to the
other.  Up to the height `M` and off a region `U` that `D` does not meet, it lies over a
homeomorphism `S` of the plane with a point at infinity, which carries `D` to `D'`. -/
theorem exists_sphere_position {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D D' : PlaneDiagram n} (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (h : D.SphereIsotopic D') (M : ℝ) :
    ∃ (β : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3)))
      (S : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)))
      (U : Set (OnePoint (EuclideanSpace ℝ (Fin 2)))) (τ : Equiv.Perm (Fin n))
      (χ : Fin n → ℝ → ℝ), (∀ i, IsCircleReparam (χ i)) ∧
      (∀ i t, β (L i t) = L' (τ i) (χ i t)) ∧ (∀ i t, S (D i t) = D' (τ i) (χ i t)) ∧
      IsPreconnected U ∧ S.symm OnePoint.infty ∈ U ∧
      (∀ i t, (D i t : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), |x 2| ≤ M →
        (vertProj x : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U →
        ∃ y : EuclideanSpace ℝ (Fin 3), β x = y ∧ S (vertProj x) = vertProj y := by
  obtain ⟨S, σ, φ, hφ, hS, hover⟩ := exists_onePoint_of_sphereIsotopic h
  obtain ⟨β, U, z, hz, hzper, horder, hβ, hU, hSU, hDU, hreg⟩ := exists_over_sphere hD.1 S hφ hS M
  obtain ⟨G, θ, ψ, hψ, hGθ, hG⟩ := exists_levelling hD' hz hzper fun i j s t h hne => by
    rw [hover, horder i j s t h]
    refine hD.2 _ _ _ _ (OnePoint.coe_injective (S.injective (by rw [hS, hS, h]))) fun h' => hne ?_
    exact (sameParam_reparam_iff hφ).1 ⟨σ.injective h'.1, h'.2⟩
  have hβG : ∀ i t, (β.trans G.onePointCongr) (L (σ i) (φ i t)) = L' i (ψ i t) := fun i t => by
    rw [Homeomorph.trans_apply, hβ]
    exact congrArg OnePoint.some (hG i t)
  have hSθ : ∀ i t, (S.trans θ.onePointCongr) (D (σ i) (φ i t)) = D' i (ψ i t) := fun i t => by
    rw [Homeomorph.trans_apply, hS]
    refine congrArg OnePoint.some ?_
    have h1 := hGθ (overPoint (D' i t) (z i t))
    rw [hG, vertProj_overPoint] at h1
    exact h1.symm.trans (hD'.1 _ _).symm
  have key : ∀ i t, L i t = L (σ (σ.symm i)) (φ (σ.symm i) (invFun (φ (σ.symm i)) t)) ∧
      D i t = D (σ (σ.symm i)) (φ (σ.symm i) (invFun (φ (σ.symm i)) t)) := fun i t => by
    rw [(hφ _).apply_invFun, σ.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  refine ⟨β.trans G.onePointCongr, S.trans θ.onePointCongr, U, σ.symm,
    fun i => ψ (σ.symm i) ∘ invFun (φ (σ.symm i)), fun i => (hψ _).comp (hφ _).invFun,
    fun i t => ?_, fun i t => ?_, hU, hSU, hDU, fun x hx hxU => ?_⟩
  · rw [(key i t).1, hβG]
    rfl
  · rw [(key i t).2, hSθ]
    rfl
  · obtain ⟨y, h1, h2⟩ := hreg x hx hxU
    refine ⟨G y, ?_, ?_⟩
    · rw [Homeomorph.trans_apply, h1]
      rfl
    · rw [Homeomorph.trans_apply, h2, hGθ]
      rfl

end FurtherProofs.DiscPair

end
