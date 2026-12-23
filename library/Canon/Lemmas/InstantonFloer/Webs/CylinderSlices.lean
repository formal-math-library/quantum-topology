/-
The operator `∂̄ + ∂̄*` of a cylinder is the derivative in time plus an operator of the slices.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderAlgebra
import Canon.Lemmas.InstantonFloer.Webs.CylinderRules
import Canon.Lemmas.InstantonFloer.Webs.DolbeaultRules

/-!
# The slices of the operator `∂̄_B + ∂̄_B*` of a cylinder

A field `ξ` of length one on a 3-dimensional bifold gives an almost complex structure of the
cylinder.  For a path `B` of connections the operator `∂̄_B + ∂̄_B*` is `d/dt + S D_B - I S D_B I`,
where `D_B` is the extended Hessian, `I` the complex structure of the field on pairs `(h, b)` and
`S (h, b) = (h, (b - b(ξ) ξ♭) / 2)`.

## Main result

* `InstantonWeb.Dolbeault.cylinderOperator_apply`: **the operator on the cylinder.**
-/

open scoped Manifold ContDiff Matrix
open InstantonWeb.FlatModel (zero_smul_end)

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonWeb.Dolbeault

/-- The real part of the part of type `(0, 2)` of a complex 2-form. -/
theorem antiTwo_fst {n : ℕ} (J : Coord n → Matrix (Fin n) (Fin n) ℝ)
    (p q : Coord n → Fin n → Fin n → End3) (z : Coord n) (μ ν : Fin n) :
    (antiTwo J (p, q)).1 z μ ν = (4 : ℝ)⁻¹ • (p z μ ν - rotateLeft J q z μ ν -
      (rotateRight J q z μ ν + rotateRight J (rotateLeft J p) z μ ν)) := by
  have h : rotateRight J ((2 : ℝ)⁻¹ • (q + rotateLeft J p)) z μ ν =
      (2 : ℝ)⁻¹ • (rotateRight J q z μ ν + rotateRight J (rotateLeft J p) z μ ν) := by
    simp only [rotateRight, Pi.smul_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum, smul_comm (2 : ℝ)⁻¹]
  change (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • (p z μ ν + -rotateLeft J q z μ ν) +
    -rotateRight J ((2 : ℝ)⁻¹ • (q + rotateLeft J p)) z μ ν) = _
  rw [h]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {ξ : A.Index → Coord 3 → Coord 3}
  {u : ℝ → FramePair A} {i : A.Index} {t : ℝ} {x : Coord 3}

/-- The 1-form part of the complex structure of a field. -/
theorem fieldI_snd (v : FramePair A) (i : A.Index) (x : Coord 3) (k : Fin 3) :
    (fieldI g ξ v).2 i x k =
      (g.gram i x *ᵥ ξ i x) k • v.1 i x + crossForm (g.gram i x) (ξ i x) (v.2 i x) k :=
  rfl

/-- The 1-form part of `halfNormal`. -/
theorem halfNormal_snd (v : FramePair A) (i : A.Index) (x : Coord 3) (k : Fin 3) :
    (halfNormal g ξ v).2 i x k =
      (2 : ℝ)⁻¹ • (v.2 i x k - (g.gram i x *ᵥ ξ i x) k • ∑ ν, ξ i x ν • v.2 i x ν) :=
  rfl

/-- Length one in terms of matrices. -/
private theorem dotProduct_mulVec_of_unit {G : Matrix (Fin 3) (Fin 3) ℝ} {f : Fin 3 → ℝ}
    (hf : ∑ μ, ∑ ν, G μ ν * f μ * f ν = 1) : f ⬝ᵥ G *ᵥ f = 1 := by
  rw [← hf]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The complex structure of a field is additive. -/
theorem fieldI_add (u v : FramePair A) : fieldI g ξ (u + v) = fieldI g ξ u + fieldI g ξ v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [fieldI, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      neg_add]
  · simp only [fieldI_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, crossForm_add]
    abel

/-- The complex structure of a field commutes with scalars. -/
theorem fieldI_smul (c : ℝ) (v : FramePair A) : fieldI g ξ (c • v) = c • fieldI g ξ v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [fieldI, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_comm _ c, smul_neg,
      Finset.smul_sum]
  · simp only [fieldI_snd, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_comm _ c, smul_add,
      crossForm_smul]

/-- The complex structure of a field of length one has the square `-1`. -/
theorem fieldI_fieldI (hx : x ∈ A.domain i)
    (hf : ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν = 1) (v : FramePair A) :
    (fieldI g ξ (fieldI g ξ v)).1 i x = -v.1 i x ∧
      ∀ k, (fieldI g ξ (fieldI g ξ v)).2 i x k = -v.2 i x k := by
  have hG := g.posDef_gram i x hx
  have hf' := dotProduct_mulVec_of_unit hf
  have h2 : (fieldI g ξ v).2 i x = (fun l => (g.gram i x *ᵥ ξ i x) l • v.1 i x) +
      crossForm (g.gram i x) (ξ i x) (v.2 i x) := rfl
  constructor
  · change -∑ μ, ξ i x μ • (fieldI g ξ v).2 i x μ = _
    rw [h2]
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
    rw [show ∑ μ, ξ i x μ * (g.gram i x *ᵥ ξ i x) μ = 1 from hf', one_smul,
      sum_crossForm (show (g.gram i x)ᵀ = g.gram i x from hG.isHermitian.eq), add_zero]
  · intro k
    rw [fieldI_snd, h2, crossForm_add, crossForm_flat, crossForm_crossForm hG hf']
    change _ • -∑ μ, ξ i x μ • v.2 i x μ + _ = _
    module

/-- The 1-form `u ∘ J` of a path of pairs is that of the pairs `-I u`. -/
theorem rotate_cylinderForm (u : ℝ → FramePair A) (i : A.Index) :
    rotate (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
      (cylinderForm u i) = -cylinderForm (fun s => fieldI g ξ (u s)) i := by
  ext1 z
  refine funext (Fin.cases ?_ fun k => ?_)
  · simp only [rotate, Fin.sum_univ_succ (n := 3), fieldStructure_zero_zero,
      fieldStructure_succ_zero, zero_smul_end, zero_add]
    exact (neg_neg _).symm
  · simp only [rotate, Fin.sum_univ_succ (n := 3), fieldStructure_zero_succ,
      fieldStructure_succ_succ]
    change _ = -((fieldI (A := A) g ξ (u (z 0))).2 i (spacePart z) k)
    rw [fieldI_snd]
    simp only [crossForm, Fin.sum_univ_three, cross_apply, cylinderForm, Fin.cons_zero,
      Fin.cons_succ, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    module

/-- The derivatives in time of a path of pairs at a point. -/
theorem IsDifferentiableAt.hasDerivAt (hu : IsDifferentiableAt u i t x) :
    HasDerivAt (fun s => (u s).1 i x) (deriv (fun s => (u s).1 i x) t) t ∧
      ∀ μ, HasDerivAt (fun s => (u s).2 i x μ) (deriv (fun s => (u s).2 i x μ) t) t := by
  have h : DifferentiableAt ℝ (fun s : ℝ => (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  exact ⟨(hu.1.comp (f := fun s => (s, x)) t h).hasDerivAt,
    fun μ => ((hu.2 μ).comp (f := fun s => (s, x)) t h).hasDerivAt⟩

/-- The pairs `I u` are differentiable with `u`. -/
theorem IsDifferentiableAt.fieldI (hu : IsDifferentiableAt u i t x) (hx : x ∈ A.domain i)
    (hξ : DifferentiableAt ℝ (ξ i) x) :
    IsDifferentiableAt (fun s => Dolbeault.fieldI g ξ (u s)) i t x := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  have hc {f : Coord 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
      DifferentiableAt ℝ (fun p : ℝ × Coord 3 => f p.2) (t, x) :=
    DifferentiableAt.comp (g := f) (t, x) hf differentiableAt_snd
  have h1 (μ) : DifferentiableAt ℝ (fun y => ξ i y μ) x := by fun_prop
  have h2 (μ ν) : DifferentiableAt ℝ (fun y => g.gram i y μ ν) x :=
    ((g.contDiffOn_gram i μ ν).contDiffAt hn).differentiableAt (by simp)
  have h3 := (((GaugeAnalysis.contDiffOn_sqrt_det g i).contDiffAt hn).differentiableAt (by simp)).inv
    (GaugeAnalysis.sqrt_det_pos g hx).ne'
  have h4 (μ) : DifferentiableAt ℝ (fun y => (g.gram i y *ᵥ ξ i y) μ) x := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  refine ⟨DifferentiableAt.fun_neg (DifferentiableAt.fun_sum fun μ _ => (hc (h1 μ)).smul (hu.2 μ)),
    fun μ => ((hc (h4 μ)).smul hu.1).add ((hc h3).smul (DifferentiableAt.fun_sum fun d _ =>
      (hc (h2 μ d)).smul (((hc (h4 _)).smul (hu.2 _)).sub ((hc (h4 _)).smul (hu.2 _)))))⟩

/-- The derivative in time of `*(f♭ ∧ b)`. -/
theorem hasDerivAt_crossForm {G : Matrix (Fin 3) (Fin 3) ℝ} {f : Fin 3 → ℝ}
    {b : ℝ → Fin 3 → End3} {b' : Fin 3 → End3} (h : ∀ μ, HasDerivAt (fun s => b s μ) (b' μ) t)
    (k : Fin 3) : HasDerivAt (fun s => crossForm G f (b s) k) (crossForm G f b' k) t := by
  unfold crossForm
  exact HasDerivAt.fun_const_smul _ (HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_const_smul _
    (HasDerivAt.fun_sub (HasDerivAt.fun_const_smul _ (h _)) (HasDerivAt.fun_const_smul _ (h _))))

/-- The derivative in time of the pairs `I u`. -/
theorem IsDifferentiableAt.deriv_fieldI (hu : IsDifferentiableAt u i t x) :
    deriv (fun s => (Dolbeault.fieldI g ξ (u s)).1 i x) t =
        -∑ μ, ξ i x μ • deriv (fun s => (u s).2 i x μ) t ∧
      ∀ k, deriv (fun s => (Dolbeault.fieldI g ξ (u s)).2 i x k) t =
        (g.gram i x *ᵥ ξ i x) k • deriv (fun s => (u s).1 i x) t +
          crossForm (g.gram i x) (ξ i x) (fun μ => deriv (fun s => (u s).2 i x μ) t) k := by
  obtain ⟨h1, h2⟩ := hu.hasDerivAt
  exact ⟨(HasDerivAt.fun_neg (HasDerivAt.fun_sum fun μ _ => (h2 μ).const_smul (ξ i x μ))).deriv,
    fun k => (HasDerivAt.fun_add (h1.fun_const_smul _) (hasDerivAt_crossForm h2 k)).deriv⟩

/-- The exterior derivative is alternating. -/
theorem derivOne_antisymm {n : ℕ} (B b : Coord n → Fin n → End3) (z : Coord n) (μ ν : Fin n) :
    derivOne B b z ν μ = -derivOne B b z μ ν := by
  simp only [derivOne]
  abel

/-- The time part of the covariant derivative of a path of pairs. -/
theorem timePart_derivOne (hu : IsDifferentiableAt u i t x) (B : ℝ → FrameOneForm A) (k : Fin 3) :
    timePart (g.gram i x) (derivOne (cylinderForm (fun s => (0, B s)) i) (cylinderForm u i)
      (timeCons t x)) k =
        deriv (fun s => (u s).2 i x k) t + (hessian g (B t) (u t)).2 i x k := by
  simp only [timePart, derivOne_cylinderForm_zero hu, derivOne_cylinderForm_succ hu]
  change _ = _ + (starTwo g (covCurl (B t) (u t).2) i x k - covDeriv (B t) (u t).1 i x k)
  rw [starTwo]
  abel

/-- The 1-form of `halfNormal` vanishes on the field. -/
theorem sum_halfNormal (hf : ξ i x ⬝ᵥ g.gram i x *ᵥ ξ i x = 1) (v : FramePair A) :
    ∑ μ, ξ i x μ • (halfNormal g ξ v).2 i x μ = 0 := by
  simp only [halfNormal_snd, smul_comm (ξ i x _) (2 : ℝ)⁻¹, ← Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib, ← smul_assoc (ξ i x _) ((g.gram i x *ᵥ ξ i x) _), smul_eq_mul,
    ← Finset.sum_smul]
  rw [show ∑ μ, ξ i x μ * (g.gram i x *ᵥ ξ i x) μ = 1 from hf, one_smul, sub_self]

/-- The vector product of the field with the 1-form of `halfNormal`. -/
theorem crossForm_halfNormal (v : FramePair A) (k : Fin 3) :
    crossForm (g.gram i x) (ξ i x) ((halfNormal g ξ v).2 i x) k =
      (2 : ℝ)⁻¹ • crossForm (g.gram i x) (ξ i x) (v.2 i x) k := by
  have h : (halfNormal g ξ v).2 i x = (2 : ℝ)⁻¹ • (v.2 i x +
      (-1 : ℝ) • fun μ => (g.gram i x *ᵥ ξ i x) μ • ∑ ν, ξ i x ν • v.2 i x ν) := by
    funext μ
    rw [halfNormal_snd, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  rw [h, crossForm_smul, crossForm_add, crossForm_smul, crossForm_flat, smul_zero, add_zero]

/-- The 1-form part of `∂̄_B + ∂̄_B*` by the covariant derivatives. -/
theorem cylinderOperator_snd (B : ℝ → FrameOneForm A) (k : Fin 3) :
    (cylinderOperator g ξ B u t).2 i x k = (2 : ℝ) • (antiTwo
      (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
      (derivOne (cylinderForm (fun s => (0, B s)) i) (cylinderForm u i),
        derivOne (cylinderForm (fun s => (0, B s)) i) (rotate
          (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
          (cylinderForm u i)))).1 (timeCons t x) 0 k.succ -
      ((fieldStructure (g.gram i x) (ξ i x))ᵀ * productGram (g.gram i x)) 0 k.succ •
        derivAdjoint (fun z => productGram (g.gram i (spacePart z)))
          (cylinderForm (fun s => (0, B s)) i) (rotate
          (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
          (cylinderForm u i)) (timeCons t x) :=
  rfl

/-- **The operator `∂̄_B + ∂̄_B*` of the cylinder** is the derivative in time plus the operator of
the slices. -/
theorem cylinderOperator_apply (hx : x ∈ A.domain i) (hξ : DifferentiableAt ℝ (ξ i) x)
    (hf : ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν = 1) (hu : IsDifferentiableAt u i t x)
    (B : ℝ → FrameOneForm A) :
    (cylinderOperator g ξ B u t).1 i x =
        deriv (fun s => (u s).1 i x) t + (sliceOperator g ξ (B t) (u t)).1 i x ∧
      ∀ k, (cylinderOperator g ξ B u t).2 i x k =
        deriv (fun s => (u s).2 i x k) t + (sliceOperator g ξ (B t) (u t)).2 i x k := by
  have hI := hu.fieldI (g := g) hx hξ
  have hf' := dotProduct_mulVec_of_unit hf
  constructor
  · refine (neg_derivAdjoint_cylinderForm hu B g hx).trans ?_
    have h := sum_halfNormal hf' (hessian g (B t) (Dolbeault.fieldI g ξ (u t)))
    change _ = _ + (-covAdjoint g (B t) (u t).2 i x - -∑ μ, ξ i x μ •
      (halfNormal g ξ (hessian g (B t) (Dolbeault.fieldI g ξ (u t)))).2 i x μ)
    rw [h]
    abel
  · intro k
    set z := timeCons t x
    set p := derivOne (cylinderForm (fun s => (0, B s)) i) (cylinderForm u i) with hp
    set p' := derivOne (cylinderForm (fun s => (0, B s)) i)
      (cylinderForm (fun s => Dolbeault.fieldI g ξ (u s)) i) with hp'
    have h1 := sub_sum_fieldStructure (g.posDef_gram i x hx) hf' (p := p z)
      (derivOne_antisymm _ _ z) k
    have h2 := sum_fieldStructure_add (f := ξ i x) (g.posDef_gram i x hx) (p := p' z)
      (derivOne_antisymm _ _ z) k
    have h3 := neg_derivAdjoint_cylinderForm hI B g hx
    have hΩ : ((fieldStructure (g.gram i x) (ξ i x))ᵀ * productGram (g.gram i x)) 0 k.succ =
        (g.gram i x *ᵥ ξ i x) k := by
      have hs : (g.gram i x)ᵀ = g.gram i x := (g.posDef_gram i x hx).isHermitian.eq
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.transpose_apply, fieldStructure_zero_zero, fieldStructure_succ_zero,
        Matrix.mulVec, dotProduct, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun l _ => (mul_comm _ _).trans
        (congrArg (· * ξ i x l) (congrFun₂ hs k l))
    have hT : timePart (g.gram i x) (p z) =
        fun μ => deriv (fun s => (u s).2 i x μ) t + (hessian g (B t) (u t)).2 i x μ :=
      funext fun μ => timePart_derivOne hu B μ
    have hT' : timePart (g.gram i x) (p' z) =
        (fun μ => (g.gram i x *ᵥ ξ i x) μ • deriv (fun s => (u s).1 i x) t) +
          crossForm (g.gram i x) (ξ i x) (fun μ => deriv (fun s => (u s).2 i x μ) t) +
            (hessian g (B t) (Dolbeault.fieldI g ξ (u t))).2 i x :=
      funext fun μ => (timePart_derivOne hI B μ).trans
        (congrArg (· + _) (hu.deriv_fieldI.2 μ))
    have hS : (sliceOperator g ξ (B t) (u t)).2 i x k =
        (halfNormal g ξ (hessian g (B t) (u t))).2 i x k -
          ((g.gram i x *ᵥ ξ i x) k • -covAdjoint g (B t) (Dolbeault.fieldI g ξ (u t)).2 i x +
            crossForm (g.gram i x) (ξ i x)
              ((halfNormal g ξ (hessian g (B t) (Dolbeault.fieldI g ξ (u t)))).2 i x) k) := rfl
    have hL : rotateLeft (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
        (-p') z 0 k.succ + rotateRight
          (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z))) (-p') z 0 k.succ =
        crossForm (g.gram i x) (ξ i x) (timePart (g.gram i x) (p' z)) k := by
      rw [← neg_eq_iff_eq_neg.2 h2, neg_add]
      simp only [rotateLeft, rotateRight, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
      rfl
    have hR : p z 0 k.succ - rotateRight
        (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z))) (rotateLeft
          (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z))) p) z 0 k.succ =
        timePart (g.gram i x) (p z) k - (g.gram i x *ᵥ ξ i x) k •
          ∑ ν, ξ i x ν • timePart (g.gram i x) (p z) ν := h1
    rw [hT', crossForm_add, crossForm_add, crossForm_flat, zero_add,
      crossForm_crossForm (g.posDef_gram i x hx) hf'] at hL
    simp only [hT, smul_add, Finset.sum_add_distrib] at hR
    rw [hu.deriv_fieldI.1] at h3
    rw [cylinderOperator_snd, rotate_cylinderForm, derivOne_neg, derivAdjoint_neg, antiTwo_fst, hΩ,
      hS, crossForm_halfNormal, halfNormal_snd, Pi.neg_apply, h3]
    linear_combination (norm := module) (2 : ℝ)⁻¹ • hR - (2 : ℝ)⁻¹ • hL

end InstantonWeb.Dolbeault
