/-
Orthogonal almost complex structures on a cobordism.
-/
import Canon.Lemmas.InstantonFloer.OrbifoldLipschitz
import Canon.Lemmas.InstantonFloer.OrthogonalPart
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure

/-!
# Orthogonal almost complex structures on a cobordism

Let `j` be an almost complex structure on a cobordism that is orthogonal for the metric of the data.
On the two ends it is the structure of the vector field of the end, divided by its length, and off
the surface it is the orthogonal structure `j.orthogonal` that belongs to it.

## Main definitions and results

* `IsStructureOfField K G v J`: the field `J` on a slice is the structure of the vector field `v`.
* `IsOrbifoldMetricAlong.posDef`: an orbifold metric is positive definite.
* `AlmostComplexStructure.IsOrthogonalPart`: the orthogonal structure that belongs to `j`, on the
  orbifold.
* `AlmostComplexStructure.IsOrthogonal.ends`: orthogonal structures on the two ends.
* `AlmostComplexStructure.IsOrthogonal.orthogonal_eq`: orthogonal structures are their orthogonal
  part.
-/

open scoped Manifold Quaternion
open Matrix Metric

noncomputable section

namespace SingularInstanton

/-- The field `J` on a slice is, off the link `K`, the structure of the vector field `v` for the
metric `dt² + G`: the complex structure `u ↦ -u ∘ J` on 1-forms `u = γ dt + b` is
`I(γ, b) = (-b(v), γ v♭ + * (v♭ ∧ b))`, with `v` divided by its length, so that `J(∂/∂t) = v`. -/
def IsStructureOfField {n : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) (J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x : ℍ[ℝ], ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (K i θ)) → ∀ u : Pair,
    (applyMatrix (fun y => -(J y).transpose) u).1 x =
        (complexStructure G (unitField G v) u).1 x ∧
      ∀ k, (applyMatrix (fun y => -(J y).transpose) u).2 k x =
        (complexStructure G (unitField G v) u).2 k x

/-- The first column of an orthogonal almost complex structure on the end of a cobordism is the
field divided by its length. -/
theorem first_column_eq {J : Matrix (Fin 4) (Fin 4) ℝ} {g : Gram} {x : ℍ[ℝ]}
    (hG : (productGram (g x)).PosDef) (hJ : J * J = -1)
    (ho : Jᵀ * productGram (g x) * J = productGram (g x)) {v : Fin 3 → ℍ[ℝ] → ℝ} {r : ℝ}
    (hr : 0 < r) (hv : ∀ k : Fin 3, J k.succ 0 = r * v k x) :
    J 0 0 = 0 ∧ ∀ k : Fin 3, J k.succ 0 = unitField g v k x := by
  have p0 (k : Fin 3) : productGram (g x) 0 k.succ = 0 := rfl
  have p0' (k : Fin 3) : productGram (g x) k.succ 0 = 0 := rfl
  have p00 : productGram (g x) 0 0 = 1 := rfl
  have p1 (k l : Fin 3) : productGram (g x) k.succ l.succ = g x k l := rfl
  have h00 : J 0 0 = 0 := by
    have h1 := congrFun (congrFun (transpose_mul_eq_neg hG hJ ho) 0) 0
    rw [transpose_apply, Matrix.neg_apply, Matrix.mul_apply] at h1
    simp only [Fin.sum_univ_succ (n := 3), p0, p00, zero_mul, Finset.sum_const_zero, add_zero,
      one_mul] at h1
    linarith
  have h1 : r ^ 2 * ∑ b, ∑ c, g x b c * v b x * v c x = 1 := by
    have h2 := congrFun (congrFun ho 0) 0
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), p0', p00, p1, transpose_apply,
      h00, hv, mul_zero, zero_mul, Finset.sum_const_zero, zero_add] at h2
    rw [← h2, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  refine ⟨h00, fun k ↦ ?_⟩
  have h2 : ∑ b, ∑ c, g x b c * v b x * v c x = r⁻¹ ^ 2 := by
    field_simp
    linarith
  rw [unitField, h2, Real.sqrt_sq (inv_pos.2 hr).le, hv, div_inv_eq_mul, mul_comm]

/-- **An orthogonal almost complex structure on the end of a cobordism** is the structure of its
vector field. -/
theorem applyMatrix_eq_complexStructure {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} {g : Gram} {x : ℍ[ℝ]}
    (hG : (productGram (g x)).PosDef) (hJ : J x * J x = -1) (hp : IsPositive (J x))
    (ho : (J x)ᵀ * productGram (g x) * J x = productGram (g x)) {v : Fin 3 → ℍ[ℝ] → ℝ} {r : ℝ}
    (hr : 0 < r) (hv : ∀ k : Fin 3, J x k.succ 0 = r * v k x) (u : Pair) :
    (applyMatrix (fun y => -(J y)ᵀ) u).1 x = (complexStructure g (unitField g v) u).1 x ∧
      ∀ k, (applyMatrix (fun y => -(J y)ᵀ) u).2 k x =
        (complexStructure g (unitField g v) u).2 k x := by
  obtain ⟨h00, h1⟩ := first_column_eq hG hJ ho hr hv
  have p0 (k : Fin 3) : productGram (g x) 0 k.succ = 0 := rfl
  have p0' (k : Fin 3) : productGram (g x) k.succ 0 = 0 := rfl
  have p00 : productGram (g x) 0 0 = 1 := rfl
  have p1 (k l : Fin 3) : productGram (g x) k.succ l.succ = g x k l := rfl
  have hs := transpose_mul_eq_neg hG hJ ho
  have hD := dualMatrix_mul_eq hG hJ hp ho
  have hs0 : 0 < Real.sqrt (productGram (g x)).det := Real.sqrt_pos.2 hG.det_pos
  rw [FurtherProofs.SingularCube.det_productGram] at hD hs0
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℝ, ∀ k, ∑ d, g x k d * unitField g v d x = m k := ⟨_, fun _ ↦ rfl⟩
  have hΩ (k : Fin 3) : (productGram (g x) * J x) k.succ 0 = m k := by
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_succ (n := 3), p0', p1, h1, zero_mul, zero_add, hm]
  have hΩ' (k : Fin 3) : (productGram (g x) * J x) 0 k.succ = -m k := by
    have := congrFun (congrFun hs k.succ) 0
    rw [transpose_apply, Matrix.neg_apply, hΩ] at this
    exact this
  have hJ0 (k : Fin 3) : J x 0 k.succ = -m k := by
    rw [← hΩ' k, Matrix.mul_apply]
    simp only [Fin.sum_univ_succ (n := 3), p0, p00, zero_mul, one_mul, Finset.sum_const_zero,
      add_zero]
  have hJ1 (l k : Fin 3) : J x l.succ k.succ = (Real.sqrt (g x).det)⁻¹ *
      ∑ i : Fin 3, dualMatrix (productGram (g x) * J x) l.succ i.succ * g x i k := by
    have := congrFun (congrFun hD l.succ) k.succ
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [eq_inv_mul_iff_mul_eq₀ hs0.ne', ← this]
    simp only [Fin.sum_univ_succ (n := 3), p0, p1, mul_zero, zero_add]
  generalize productGram (g x) * J x = Ω at hΩ hΩ' hJ1
  constructor
  · simp [applyMatrix, complexStructure, h00, h1]
  · intro k
    simp only [applyMatrix, complexStructure, starTwo, Matrix.neg_apply, transpose_apply, hJ0, hJ1,
      neg_neg, hm]
    have hsym (i : Fin 3) : g x i k = g x k i :=
      congrFun (congrFun (isHermitian_iff_isSymm.1 hG.1) k.succ) i.succ
    have d (i : Fin 3) : dualMatrix Ω i.succ i.succ = 0 := by fin_cases i <;> rfl
    have d01 : dualMatrix Ω (0 : Fin 3).succ (1 : Fin 3).succ = -m 2 := hΩ' 2
    have d02 : dualMatrix Ω (0 : Fin 3).succ (2 : Fin 3).succ = m 1 := hΩ 1
    have d10 : dualMatrix Ω (1 : Fin 3).succ (0 : Fin 3).succ = m 2 := hΩ 2
    have d12 : dualMatrix Ω (1 : Fin 3).succ (2 : Fin 3).succ = -m 0 := hΩ' 0
    have d20 : dualMatrix Ω (2 : Fin 3).succ (0 : Fin 3).succ = -m 1 := hΩ' 1
    have d21 : dualMatrix Ω (2 : Fin 3).succ (1 : Fin 3).succ = m 0 := hΩ 0
    simp only [Fin.sum_univ_three, d, d01, d02, d10, d12, d20, d21, hsym, Fin.isValue,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    module

/-- In the collars of a cobordism the orthogonal structure that belongs to an orthogonal one stays
the same. -/
theorem orthogonalPart_collar {J : Matrix (Fin 4) (Fin 4) ℝ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : (productGram g).PosDef) (hJ : J * J = -1) (hp : IsPositive J)
    (ho : Jᵀ * productGram g * J = productGram g) {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ k : Fin 3, J k.succ 0 = r * v k) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    orthogonalPart (productGram g) ((1 - s) • J + s • timeTo v) = J := by
  refine orthogonalPart_eq_of_selfDualEnd (s := (1 - s) * 4 + s * r⁻¹) ?_ hJ ?_
  · have h1 : 0 < r⁻¹ := inv_pos.2 hr
    rcases hs.eq_or_lt with rfl | hs
    · norm_num
    · nlinarith [mul_pos hs h1]
  · rw [selfDualEnd_add, selfDualEnd_eq hG hJ hp ho, selfDualEnd_timeTo hG hJ hp ho hr hv,
      smul_smul, smul_smul, ← add_smul]

/-- **An orthogonal structure that belongs to the fields of the ends** is the orthogonal structure
that belongs to it, at each point where the metric is that of a cylinder on the ends. -/
theorem orthogonalStructure_eq {J G : Gram4} {s₁ s₀ : ℝ} (hs : s₁ < s₀) {v₁ v₀ : Fin 3 → ℍ[ℝ] → ℝ}
    {t : ℝ} {x : ℍ[ℝ]} (hG : (G t x).PosDef) (hJ : J t x * J t x = -1) (hp : IsPositive (J t x))
    (ho : (J t x)ᵀ * G t x * J t x = G t x)
    (h₁ : t ≤ s₁ →
      (∃ g, G t x = productGram g) ∧ ∃ r > 0, ∀ k : Fin 3, J t x k.succ 0 = r * v₁ k x)
    (h₀ : s₀ ≤ t →
      (∃ g, G t x = productGram g) ∧ ∃ r > 0, ∀ k : Fin 3, J t x k.succ 0 = r * v₀ k x) :
    orthogonalStructure J G s₁ s₀ v₁ v₀ t x = J t x := by
  rw [orthogonalStructure]
  rcases le_total t s₁ with ht | ht
  · obtain ⟨⟨g, e⟩, r, hr, hv⟩ := h₁ ht
    rw [e] at hG ho ⊢
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - s₀ ≤ 0), zero_smul, add_zero,
      sub_zero]
    exact orthogonalPart_collar hG hJ hp ho hr hv (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : s₁ - t ≤ 0), zero_smul, add_zero,
    sub_zero]
  rcases le_total s₀ t with ht' | ht'
  · obtain ⟨⟨g, e⟩, r, hr, hv⟩ := h₀ ht'
    rw [e] at hG ho ⊢
    exact orthogonalPart_collar hG hJ hp ho hr hv (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - s₀ ≤ 0), zero_smul, add_zero,
      sub_zero, one_smul]
    exact orthogonalPart_eq hG hJ hp ho

/-- Off the surface an orbifold metric is positive definite. -/
theorem IsOrbifoldMetricAlong.posDef {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (h : IsOrbifoldMetricAlong S G) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    (G t x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (h.1 t x hx hS) fun c hc => ?_
  obtain ⟨U, ζ, Q, hU, hζ, -, -, h3, h4⟩ := h.2 t x hx
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ t x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hw0 : w ≠ 0 := fun h0 => hS ((hζ.2.2.1 t x hx hU).1 (by rw [← hw, h0]; simp))
  have h5 : star c ⬝ᵥ (G t x).mulVec c = ∑ μ, ∑ ν, G t x μ ν * c μ * c ν := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h5, h3 t x w ⟨hx, hU, hw⟩ hw0 c]
  exact h4 t x w ⟨hx, hU, hw⟩ c _ (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw0)) (.inl hc)

namespace AlmostComplexStructure

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {j : AlmostComplexStructure S J₁ J₀}

/-- The field `J` is, off the surface, the orthogonal structure that belongs to `j` for the metric
of the data `c`: an almost complex structure of the orbifold and an isometry, which far out on the
ends is the structure of the vector field of the end. -/
structure IsOrthogonalPart (j : AlmostComplexStructure S J₁ J₀) (c : CobordismData S a₁ a₀)
    (J : Gram4) : Prop extends IsOrbifoldComplex S J where
  isometry : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J t x)ᵀ * c.metric t x * J t x = c.metric t x
  ends₁ : ∀ t ≤ -1, IsStructureOfField Γ₁.link a₁.metric J₁.toFun (J t)
  ends₀ : ∀ t, 2 ≤ t → IsStructureOfField Γ₀.link a₀.metric J₀.toFun (J t)
  orthogonal_eq : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → j.orthogonal c.metric t x = J t x

namespace IsOrthogonal

/-- **An orthogonal structure on the two ends** is the structure of the vector field of the end. -/
theorem ends (hJ : j.IsOrthogonal c.metric) :
    HoldsAtEnds j.toFun (IsStructureOfField Γ₁.link a₁.metric J₁.toFun)
      (IsStructureOfField Γ₀.link a₀.metric J₀.toFun) := by
  constructor
  · intro t ht x hx hK
    have hS : (t, x) ∉ S := fun h => by
      obtain ⟨i, θ, e⟩ := (c.mem_iff_of_nonpos t ht x).1 h
      exact hK i θ e
    have hG := c.metric_ends.1 t ht x hx hK
    obtain ⟨r, hr, hv⟩ := j.field₁ x hx
    refine applyMatrix_eq_complexStructure (hG ▸ c.isOrbifoldMetricAlong.posDef hx hS)
      (j.isAlmostComplex.mul_self t x hx) (j.isAlmostComplex.isPositive t x hx)
      (hG ▸ hJ t x hx hS) hr (fun k => ?_)
    rw [j.invariant.1 t ht x hx, hv]
  · intro t ht x hx hK
    have hS : (t, x) ∉ S := fun h => by
      obtain ⟨i, θ, e⟩ := (c.mem_iff_of_one_le t ht x).1 h
      exact hK i θ e
    have hG := c.metric_ends.2 t ht x hx hK
    obtain ⟨r, hr, hv⟩ := j.field₀ x hx
    refine applyMatrix_eq_complexStructure (hG ▸ c.isOrbifoldMetricAlong.posDef hx hS)
      (j.isAlmostComplex.mul_self t x hx) (j.isAlmostComplex.isPositive t x hx)
      (hG ▸ hJ t x hx hS) hr (fun k => ?_)
    rw [j.invariant.2 t ht x hx, hv]

/-- **An orthogonal structure** is the orthogonal structure that belongs to it. -/
theorem orthogonal_eq (hJ : j.IsOrthogonal c.metric) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hS : (t, x) ∉ S) : j.orthogonal c.metric t x = j.toFun t x := by
  refine orthogonalStructure_eq one_pos (c.isOrbifoldMetricAlong.posDef hx hS)
    (j.isAlmostComplex.mul_self t x hx) (j.isAlmostComplex.isPositive t x hx) (hJ t x hx hS)
    (fun ht => ⟨⟨_, c.metric_ends.1 t ht x hx fun i θ e =>
      hS ((c.mem_iff_of_nonpos t ht x).2 ⟨i, θ, e⟩)⟩, ?_⟩)
    fun ht => ⟨⟨_, c.metric_ends.2 t ht x hx fun i θ e =>
      hS ((c.mem_iff_of_one_le t ht x).2 ⟨i, θ, e⟩)⟩, ?_⟩
  · obtain ⟨r, hr, hv⟩ := j.field₁ x hx
    exact ⟨r, hr, fun k => by rw [j.invariant.1 t ht x hx, hv]⟩
  · obtain ⟨r, hr, hv⟩ := j.field₀ x hx
    exact ⟨r, hr, fun k => by rw [j.invariant.2 t ht x hx, hv]⟩

/-- **An orthogonal structure** is the orthogonal structure that belongs to it, on the orbifold. -/
theorem isOrthogonalPart (hJ : j.IsOrthogonal c.metric) : j.IsOrthogonalPart c j.toFun where
  toIsOrbifoldComplex := j.isAlmostComplex.isOrbifoldComplex
  isometry := hJ
  ends₁ t ht := hJ.ends.1 t (by linarith)
  ends₀ t ht := hJ.ends.2 t (by linarith)
  orthogonal_eq _ _ hx hS := hJ.orthogonal_eq hx hS

end IsOrthogonal

end AlmostComplexStructure

end SingularInstanton
