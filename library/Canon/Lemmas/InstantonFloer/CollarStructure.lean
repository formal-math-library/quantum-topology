/-
The orthogonal structure that belongs to an almost complex structure on a cobordism, off the
surface.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.InstantonFloer.SelfDualSmooth
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear

/-!
# The orthogonal structure off the surface

Let `j` be an almost complex structure on a cobordism.  Off the surface the orthogonal structure
that belongs to `j` is a smooth almost complex structure, which is self-dual: an isometry of the
metric that induces the orientation.

## Main definitions and results

* `AlmostComplexStructure.collar`: the structure `j`, brought to the vector fields of the ends.
* `AlmostComplexStructure.orthogonal_mul_self`, `AlmostComplexStructure.isSelfDual_orthogonal`,
  `AlmostComplexStructure.contDiffOn_orthogonal_compl`
-/

open Matrix Filter Topology Metric
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace SingularInstanton

section Collars

variable {J G : Gram4} {s₁ s₀ : ℝ} (hs : s₁ < s₀) {v₁ v₀ : Fin 3 → ℍ[ℝ] → ℝ} {t : ℝ} {x : ℍ[ℝ]}
  (hG : (G t x).PosDef) (hJ : J t x * J t x = -1) (hp : IsPositive (J t x))
  (h₁ : t ≤ s₁ →
    (∃ g, G t x = productGram g) ∧ ∃ r > 0, ∀ k : Fin 3, J t x k.succ 0 = r * v₁ k x)
  (h₀ : s₀ ≤ t →
    (∃ g, G t x = productGram g) ∧ ∃ r > 0, ∀ k : Fin 3, J t x k.succ 0 = r * v₀ k x)
include hs hG hJ hp h₁ h₀

/-- An almost complex structure, brought to the vector fields of two ends, has a self-dual part. -/
theorem selfDualEnd_collars_ne_zero : selfDualEnd (G t x)
    ((1 - Real.smoothTransition (s₁ - t) - Real.smoothTransition (t - s₀)) • J t x +
      Real.smoothTransition (s₁ - t) • timeTo (v₁ · x) +
        Real.smoothTransition (t - s₀) • timeTo (v₀ · x)) ≠ 0 := by
  rcases le_total t s₁ with ht | ht
  · obtain ⟨⟨g, e⟩, r, hr, hv⟩ := h₁ ht
    rw [e] at hG ⊢
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - s₀ ≤ 0), zero_smul, add_zero,
      sub_zero]
    exact selfDualEnd_smul_add_timeTo_ne_zero hG hJ hp hr hv (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : s₁ - t ≤ 0), zero_smul, add_zero,
    sub_zero]
  rcases le_total s₀ t with ht' | ht'
  · obtain ⟨⟨g, e⟩, r, hr, hv⟩ := h₀ ht'
    rw [e] at hG ⊢
    exact selfDualEnd_smul_add_timeTo_ne_zero hG hJ hp hr hv (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - s₀ ≤ 0), zero_smul, add_zero,
      sub_zero, one_smul]
    exact selfDualEnd_ne_zero_of_isPositive hG hJ hp

/-- **The orthogonal structure** that belongs to an almost complex structure is an isometry of the
metric and an almost complex structure, and it induces the orientation. -/
theorem isometry_orthogonalStructure : let K := orthogonalStructure J G s₁ s₀ v₁ v₀ t x
    K * K = -1 ∧ IsPositive K ∧ Kᵀ * G t x * K = G t x := by
  intro K
  obtain ⟨-, -, -, h1⟩ := exists_selfDualEnd_eq_smul hG
    (selfDualEnd_collars_ne_zero hs hG hJ hp h₁ h₀)
  have h2 : IsSelfDual (G t x) K := (isSelfDual_selfDualEnd hG _).smul _
  exact ⟨h1, h2.det_planes_nonneg hG h1 _, h2.isometry hG h1⟩

end Collars

namespace AlmostComplexStructure

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {j : AlmostComplexStructure S J₁ J₀}
  {t : ℝ} {x : ℍ[ℝ]}

variable (j) in
/-- The almost complex structure, brought on the two ends to the vector field of the end. -/
def collar : Gram4 := fun t x =>
  (1 - Real.smoothTransition (0 - t) - Real.smoothTransition (t - 1)) • j.toFun t x +
    Real.smoothTransition (0 - t) • timeTo (J₁.toFun · x) +
      Real.smoothTransition (t - 1) • timeTo (J₀.toFun · x)

variable (j) in
/-- At each time the structure is brought to at most one vector field, a positive multiple of the
part of `J(∂/∂t)` tangent to the sphere. -/
theorem exists_collar_eq (t : ℝ) (hx : ‖x‖ = 1) : ∃ (b : ℝ) (v : Fin 3 → ℝ), 0 ≤ b ∧ b ≤ 1 ∧
    j.collar t x = (1 - b) • j.toFun t x + b • timeTo v ∧
      (b ≠ 0 → (t < 0 ∨ 1 < t) ∧ ∃ r > 0, ∀ k : Fin 3, j.toFun t x k.succ 0 = r * v k) := by
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨_, (J₁.toFun · x), Real.smoothTransition.nonneg (0 - t),
      Real.smoothTransition.le_one _, ?_, fun hb => ⟨.inl ?_, ?_⟩⟩
    · rw [collar, Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), zero_smul,
        sub_zero, add_zero]
    · by_contra! h
      exact hb (Real.smoothTransition.zero_of_nonpos (by linarith))
    · obtain ⟨r, hr, hv⟩ := j.field₁ x hx
      exact ⟨r, hr, fun k => by rw [j.invariant.1 t ht x hx, hv]⟩
  rcases le_or_gt 1 t with ht' | ht'
  · refine ⟨_, (J₀.toFun · x), Real.smoothTransition.nonneg (t - 1),
      Real.smoothTransition.le_one _, ?_, fun hb => ⟨.inr ?_, ?_⟩⟩
    · rw [collar, Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0), zero_smul,
        sub_zero, add_zero]
    · by_contra! h
      exact hb (Real.smoothTransition.zero_of_nonpos (by linarith))
    · obtain ⟨r, hr, hv⟩ := j.field₀ x hx
      exact ⟨r, hr, fun k => by rw [j.invariant.2 t ht' x hx, hv]⟩
  · refine ⟨0, 0, le_rfl, zero_le_one, ?_, fun h => absurd rfl h⟩
    rw [collar, Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
    simp

variable (j c) in
/-- The structure, brought to the vector fields, has a self-dual part. -/
theorem selfDualEnd_collar_ne_zero (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    selfDualEnd (c.metric t x) (j.collar t x) ≠ 0 := by
  refine selfDualEnd_collars_ne_zero one_pos (c.isOrbifoldMetricAlong.posDef hx hS)
    (j.isAlmostComplex.mul_self t x hx) (j.isAlmostComplex.isPositive t x hx)
    (fun ht => ⟨⟨_, c.metric_ends.1 t ht x hx fun i θ e =>
      hS ((c.mem_iff_of_nonpos t ht x).2 ⟨i, θ, e⟩)⟩, ?_⟩)
    fun ht => ⟨⟨_, c.metric_ends.2 t ht x hx fun i θ e =>
      hS ((c.mem_iff_of_one_le t ht x).2 ⟨i, θ, e⟩)⟩, ?_⟩
  · obtain ⟨r, hr, hv⟩ := j.field₁ x hx
    exact ⟨r, hr, fun k => by rw [j.invariant.1 t ht x hx, hv]⟩
  · obtain ⟨r, hr, hv⟩ := j.field₀ x hx
    exact ⟨r, hr, fun k => by rw [j.invariant.2 t ht x hx, hv]⟩

variable (j c) in
/-- **The orthogonal structure** is an almost complex structure. -/
theorem orthogonal_mul_self (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    j.orthogonal c.metric t x * j.orthogonal c.metric t x = -1 := by
  obtain ⟨r, hr, h1, h2⟩ := exists_selfDualEnd_eq_smul (c.isOrbifoldMetricAlong.posDef hx hS)
    (selfDualEnd_collar_ne_zero c j hx hS)
  exact h2

variable (j c) in
/-- **The orthogonal structure** is self-dual. -/
theorem isSelfDual_orthogonal (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    IsSelfDual (c.metric t x) (j.orthogonal c.metric t x) :=
  (isSelfDual_selfDualEnd (c.isOrbifoldMetricAlong.posDef hx hS) _).smul _

variable (j) in
/-- The structure, brought to the vector fields, is smooth. -/
theorem contDiffOn_collar (μ ν : Fin 4) : ContDiffOn ℝ ∞
    (fun p : ℝ × ℍ[ℝ] => j.collar p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0} := by
  have hv {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (J : TangentField K) : ContDiffOn ℝ ∞
        (fun p : ℝ × ℍ[ℝ] => timeTo (J.toFun · (‖p.2‖⁻¹ • p.2)) μ ν) {p | p.2 ≠ 0} := by
    simp only [timeTo, vecMulVec_apply]
    refine ContDiffOn.mul ?_ contDiffOn_const
    refine Fin.cases contDiffOn_const (fun l => ?_) μ
    have h1 : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => J.toFun l (‖x‖⁻¹ • x))
        {x | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} := J.smoothOn l
    exact h1.comp contDiff_snd.contDiffOn fun p hp =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hp)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => Real.smoothTransition (0 - p.1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => Real.smoothTransition (p.1 - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  simp only [collar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((((contDiff_const.sub h1).sub h2).contDiffOn.mul (j.isAlmostComplex.contDiffOn μ ν)).add
    (h1.contDiffOn.mul (hv J₁))).add (h2.contDiffOn.mul (hv J₀))

variable (c j) in
/-- **The orthogonal structure** is smooth off the surface. -/
theorem contDiffOn_orthogonal_compl (μ ν : Fin 4) : ContDiffOn ℝ ∞
    (fun p : ℝ × ℍ[ℝ] => j.orthogonal c.metric p.1 (‖p.2‖⁻¹ • p.2) μ ν)
      {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ S} := by
  intro p hp
  have hn : ‖‖p.2‖⁻¹ • p.2‖ = 1 := norm_smul_inv_norm hp.1
  have ho : IsOpen ({q : ℝ × ℍ[ℝ] | q.2 ≠ 0} ∩ toCylinder ⁻¹' Sᶜ) :=
    contDiffOn_toCylinder.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd)
      c.isSurface.isClosed.isOpen_compl
  have hU := ho.mem_nhds hp
  exact (contDiffAt_orthogonalPart
    (fun μ ν => (c.isOrbifoldMetricAlong.isSmoothOver (P := ∅) μ ν).contDiffAt
      (mem_of_superset hU fun q hq => ⟨norm_smul_inv_norm hq.1, hq.2, Set.notMem_empty _⟩))
    (fun μ ν => (j.contDiffOn_collar μ ν).contDiffAt (mem_of_superset hU fun q hq => hq.1))
    (c.isOrbifoldMetricAlong.posDef hn hp.2) (selfDualEnd_collar_ne_zero c j hn hp.2)
    μ ν).contDiffWithinAt

/-- The orthogonal structure far out on an end. -/
theorem exists_orthogonalPart_timeTo {g : Matrix (Fin 3) (Fin 3) ℝ} (hG : (productGram g).PosDef)
    {v : Fin 3 → ℝ} (h : selfDualEnd (productGram g) (timeTo v) ≠ 0) :
    ∃ r > 0, ∀ k : Fin 3, orthogonalPart (productGram g) (timeTo v) k.succ 0 = r * v k := by
  obtain ⟨s, hs, h1, -⟩ := exists_selfDualEnd_eq_smul hG h
  have h2 : productGram g *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [mulVec_single_one]
    ext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [productGram]
  have h3 : timeTo v = vecMulVec (vecCons 0 v) (productGram g *ᵥ Pi.single 0 1) := by
    rw [h2]
    rfl
  have h4 := selfDualEnd_vecMulVec_mulVec hG (x := Pi.single 0 1) (v := vecCons 0 v) (by
    rw [single_one_dotProduct, mulVec, dotProduct, Fin.sum_univ_succ]
    simp [productGram])
  rw [← h3, h2, h1, smul_mulVec] at h4
  refine ⟨s⁻¹, inv_pos.2 hs, fun k => ?_⟩
  have h5 := congrFun h4 k.succ
  simp at h5
  rw [← h5, inv_mul_cancel_left₀ hs.ne']

end AlmostComplexStructure

end SingularInstanton
