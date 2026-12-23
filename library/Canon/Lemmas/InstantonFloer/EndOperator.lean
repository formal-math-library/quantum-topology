/-
On the ends of a cobordism the linearised operator and the spaces on which it acts are those of the
Floer complexes of the ends.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.CobordismNorms
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderSpaces
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# The linearised operator of a cobordism on its ends

Where the metric of a cobordism is a product `dt² + g` the linearised operator of a path `A` of
connections is the operator `d/dt + K_{A(t)}` of the Floer complex of the end, and both act on the
same weighted spaces.  Only the values over the open complement `V` of the singular set enter.

## Main results

* `SingularInstanton.EndFraming.cobordismOperator_path`: the operator of a path.
* `SingularInstanton.EndFraming.isEquivalent_productGram`: the weighted spaces.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SingularInstanton

/-- The cylinder over the complement of a link with an arc is open. -/
theorem ArcLink.isOpen_complement_cylinder {n : ℕ}
    (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement} := by
  have e : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement} =
      {p | p.2 ≠ 0} ∩ (fun p => ‖p.2‖⁻¹ • p.2) ⁻¹' Γ.singularSetᶜ := by
    ext p
    refine ⟨fun h => ⟨fun h0 => ?_, h.2⟩, fun h => ⟨norm_smul_inv_norm h.1, h.2⟩⟩
    simpa [h0] using h.1
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne.preimage continuous_snd)
    Γ.isClosed_singularSet.isOpen_compl
  exact ((continuous_norm.comp continuous_snd).continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 hp)
    |>.smul continuous_snd.continuousOn

namespace EndFraming

/-- The Gram matrices of product metrics: the inverse and the determinant are those of the
factor, and the symbol of the operator on `dt` is the identity. -/
theorem inv_det_symbol_productGram {G : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit G.det) :
    (productGram G)⁻¹ = productGram G⁻¹ ∧ (productGram G).det = G.det ∧
      symbolMatrix (productGram G) = 1 := by
  have hi : (productGram G)⁻¹ = productGram G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hm : productGram G * productGram G⁻¹ = productGram (G * G⁻¹) := by
      ext μ ν
      refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
        simp [productGram, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hm, Matrix.mul_nonsing_inv G h]
    ext μ ν
    refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
      simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  refine ⟨hi, ?_, ?_⟩
  · have h2 : (productGram G).submatrix Fin.succ Fin.succ = G := rfl
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, h2]
    simp [productGram]
  · ext μ ν
    rw [symbolMatrix, hi]
    refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
      simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- For a product metric the electric part of the Hodge star of `dt ∧ E + β` is the Hodge star of
`β` on the factor. -/
theorem starElectric_productGram_apply {g : Gram} {x : ℍ[ℝ]} (hs : (g x).IsSymm)
    (h : 0 < (g x).det) (E : Fin 3 → ℍ[ℝ]) (β : Form) (k : Fin 3) :
    starElectric (productGram (g x)) E (fun l => β l x) k = starTwo g β k x := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr h.ne'
  have hadj : ∀ l, (g x)⁻¹ (k + 1) (l + 1) * (g x)⁻¹ (k + 2) (l + 2) -
      (g x)⁻¹ (k + 1) (l + 2) * (g x)⁻¹ (k + 2) (l + 1) = ((g x).det)⁻¹ * g x k l := fun l => by
    have hinv : (g x)⁻¹.adjugate = ((g x).det)⁻¹ • g x := by
      have h1 : (g x)⁻¹ * (g x)⁻¹.adjugate =
          ((g x).det)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [Matrix.mul_adjugate, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      calc (g x)⁻¹.adjugate = g x * ((g x)⁻¹ * (g x)⁻¹.adjugate) := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
        _ = ((g x).det)⁻¹ • g x := by rw [h1, Matrix.mul_smul, Matrix.mul_one]
    have hm : (g x)⁻¹ (k + 1) (l + 1) * (g x)⁻¹ (k + 2) (l + 2) -
        (g x)⁻¹ (k + 1) (l + 2) * (g x)⁻¹ (k + 2) (l + 1) = (g x)⁻¹.adjugate l k := by
      rw [Matrix.adjugate_fin_three]
      fin_cases k <;> fin_cases l <;> simp <;> ring
    rw [hm, hinv, Matrix.smul_apply, smul_eq_mul, hs.apply]
  obtain ⟨hi, hd, -⟩ := inv_det_symbol_productGram hu
  rw [starElectric, hd, hi, starTwo]
  have hterm : ∀ l : Fin 3,
      ((productGram (g x)⁻¹ (k + 1).succ 0 * productGram (g x)⁻¹ (k + 2).succ l.succ -
          productGram (g x)⁻¹ (k + 1).succ l.succ * productGram (g x)⁻¹ (k + 2).succ 0) • E l +
        (productGram (g x)⁻¹ (k + 1).succ (l + 1).succ *
            productGram (g x)⁻¹ (k + 2).succ (l + 2).succ -
          productGram (g x)⁻¹ (k + 1).succ (l + 2).succ *
            productGram (g x)⁻¹ (k + 2).succ (l + 1).succ) •
          β l x) = ((g x).det)⁻¹ • g x k l • β l x := fun l => by
    rw [smul_smul, ← hadj l]
    simp [productGram]
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← Finset.smul_sum, smul_smul]
  congr 1
  have h1 : Real.sqrt (g x).det ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h2 : Real.sqrt (g x).det * Real.sqrt (g x).det = (g x).det := Real.mul_self_sqrt h.le
  field_simp
  nlinarith

variable {V : Set ℍ[ℝ]} (hV : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V})
  (hV1 : ∀ x ∈ V, ‖x‖ = 1) {g : Gram} (hs : ∀ x ∈ V, (g x).IsSymm)
  (hg : ∀ x ∈ V, 0 < (g x).det) {G : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
  (hG : ∀ x ∈ V, G x = productGram (g x))

include hV hV1 hs hg hG in
/-- Over an open set where the metric is `dt² + g` the linearised operator of a path `A` of
connections, with the gradient of `f` as perturbation term, is `d/dt + K_{A(t)}`. -/
theorem cobordismOperator_path {f : Form → ℝ}
    (A : ℝ → Form) (u : PairPath) (hf : ∀ r, ∀ x ∈ V, ∀ a, DifferentiableAt ℝ
      (fun s : ℝ => variation V f (A r + s • (u r).2) a x) 0)
    (t : ℝ) :
    cobordismOperator (fun _ => V) (fun _ => G) (fun _ B => starTwo g (variation V f B))
        (fun r => (0, A r)) u t =
      restrict V (timeDeriv u t + perturbedHessian V g f (A t) (u t)) := by
  have hz : ∀ y : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), y⁆ = 0 := fun y => by simp [Ring.lie_def]
  have hu : ∀ x ∈ V, IsUnit (g x).det := fun x hx => isUnit_iff_ne_zero.mpr (hg x hx).ne'
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ V
  · have h0 : (fun s => raise (fun _ => G) u 0 s x) =
        fun s => Real.sqrt (g x).det • (u s).1 x := funext fun s => by
      simp only [raise, hG x hx, (inv_det_symbol_productGram (hu x hx)).1,
        (inv_det_symbol_productGram (hu x hx)).2.1]
      simp [productGram]
    have hk : ∀ k : Fin 3, frameDeriv k (raise (fun _ => G) u k.succ t) x =
        frameDeriv k (starOne g (u t).2 k) x := fun k => by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hc : ContinuousAt
          (fun s : ℝ => (t, x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k))) 0 := by
        fun_prop
      have hmem : (t, x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit k)) ∈
          {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V} := by
        simp [hV1 x hx, hx]
      filter_upwards [hc.preimage_mem_nhds (hV.mem_nhds hmem)] with s hs'
      have he : ‖x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)‖ = 1 := by
        rw [norm_frameCurve, hV1 x hx]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, he, inv_one, one_smul] at hs'
      simp only [raise, hG _ hs', (inv_det_symbol_productGram (hu _ hs')).1,
        (inv_det_symbol_productGram (hu _ hs')).2.1, starOne]
      simp [productGram]
    have hr : ∀ k : Fin 3, raise (fun _ => G) u k.succ t x = starOne g (u t).2 k x := fun k => by
      simp only [raise, hG x hx, (inv_det_symbol_productGram (hu x hx)).1,
        (inv_det_symbol_productGram (hu x hx)).2.1, starOne]
      simp [productGram]
    have hd : deriv (fun s => raise (fun _ => G) u 0 s x) t =
        Real.sqrt (g x).det • deriv (fun s => (u s).1 x) t := by
      rw [h0]
      exact deriv_fun_const_smul_field _ _
    have h1 : Real.sqrt (g x).det ≠ 0 := (Real.sqrt_pos.mpr (hg x hx)).ne'
    simp [cobordismOperator, restrict, hx, divergence, hd, hk, hr, hG x hx,
      (inv_det_symbol_productGram (hu x hx)).2.1, timeDeriv, perturbedHessian, extendedHessian,
      covDiv, hz, smul_add, smul_smul, inv_mul_cancel₀ h1]
  · simp [cobordismOperator, restrict, hx]
  · have hP : deriv (fun s : ℝ => starTwo g (variation V f (A t + s • (u t).2)) k x) 0 =
          starTwo g (fun a y => deriv (fun s : ℝ => variation V f (A t + s • (u t).2) a y) 0)
            k x := by
      simp only [starTwo]
      rw [deriv_fun_const_smul_field, deriv_fun_sum]
      · simp [deriv_fun_const_smul_field]
      · exact fun d _ => (hf t x hx d).fun_const_smul _
    simp only [cobordismOperator, restrict, perturbedHessian, extendedHessian, timeDeriv,
      Set.indicator_of_mem hx, Prod.snd_add, Pi.add_apply, selfDualPart, hP, hG x hx]
    rw [starElectric_productGram_apply (hs x hx) (hg x hx)]
    simp only [electric, Pi.zero_apply, hz, add_zero]
    abel
  · simp [cobordismOperator, restrict, hx]

include hV hV1 hs hg hG in
/-- The linearised operator of the constant path at `β` is `d/dt + K_β`. -/
theorem cobordismOperator_end {f : Form → ℝ}
    (β : Form) (u : PairPath) (hf : ∀ r, ∀ x ∈ V, ∀ a, DifferentiableAt ℝ
      (fun s : ℝ => variation V f (β + s • (u r).2) a x) 0)
    (t : ℝ) :
    cobordismOperator (fun _ => V) (fun _ => G) (fun _ B => starTwo g (variation V f B))
        (fun _ => (0, β)) u t =
      restrict V (timeDeriv u t + perturbedHessian V g f β (u t)) :=
  cobordismOperator_path hV hV1 hs hg hG (fun _ => β) u hf t

/-- For a positive definite metric `g` the weighted spaces over the cylinder with the metric
`dt² + g` are those of the Floer complex of the end: the norms of 1-forms are equal, and those of
the values differ by at most the factor `√2`. -/
theorem isEquivalent_productGram (hp : ∀ x ∈ V, (g x).PosDef)
    (hG : ∀ x ∈ V, G x = productGram (g x)) :
    SobolevData.IsEquivalent ⟨fun _ => V, fun _ x => Real.sqrt (G x).det,
      fun _ _ => Real.sqrt_nonneg _, formNorm fun _ => G, exists_formNorm_eq _,
      selfDualNorm fun _ => G, exists_selfDualNorm_eq _⟩ (cylinderData V g) := by
  set S : SobolevData := ⟨fun _ => V, fun _ x => Real.sqrt (G x).det,
    fun _ _ => Real.sqrt_nonneg _, formNorm fun _ => G, exists_formNorm_eq _,
    selfDualNorm fun _ => G, exists_selfDualNorm_eq _⟩
  have h0 : ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)), valueAt u p = 0 →
      (u p.1).1 (toQuaternion p.2) = 0 ∧ ∀ a, (u p.1).2 a (toQuaternion p.2) = 0 := fun u p h =>
    ⟨congrArg Prod.fst h, fun a => congrFun (congrArg Prod.snd h) a⟩
  have hu : ∀ x ∈ V, IsUnit (g x).det := fun x hx => isUnit_iff_ne_zero.mpr (hp x hx).det_pos.ne'
  refine ⟨rfl, ⟨1, fun u p h => ?_⟩, ⟨2, fun u p h => ?_⟩⟩
  · have e : S.energy (formNorm fun _ => G) u p =
        (cylinderData V g).energy (fun u t => pairNorm g (u t)) u p := by
      rcases h with hx | h
      · replace hx : toQuaternion p.2 ∈ V := hx
        simp only [SobolevData.energy, S, cylinderData, formNorm, pairNorm, hG _ hx,
          (inv_det_symbol_productGram (hu _ hx)).1, (inv_det_symbol_productGram (hu _ hx)).2.1]
        simp [productGram]
      · simp [SobolevData.energy, formNorm, pairNorm, h0 u p h]
    simpa using ⟨e.le, e.ge⟩
  · have e : ∃ q ≥ 0, ∃ r ≥ 0, S.energy
          (selfDualNorm fun _ => G) u p = q + 2 * r ∧
        (cylinderData V g).energy (fun u t => pairNorm g (u t)) u p = q + r := by
      rcases h with hx | h
      · replace hx : toQuaternion p.2 ∈ V := hx
        have hq : 0 ≤ ∑ k, ∑ l, (g (toQuaternion p.2))⁻¹ k l *
            ⟪(u p.1).2 k (toQuaternion p.2), (u p.1).2 l (toQuaternion p.2)⟫ := by
          simpa [valueForm] using valueForm_nonneg (hp _ hx) (0, fun l => (u p.1).2 l _)
        refine ⟨Real.sqrt (g (toQuaternion p.2)).det * ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2,
          by positivity, Real.sqrt (g (toQuaternion p.2)).det * _,
          mul_nonneg (Real.sqrt_nonneg _) hq, ?_, ?_⟩
        · simp only [SobolevData.energy, S, selfDualNorm, hG _ hx,
            (inv_det_symbol_productGram (hu _ hx)).1, (inv_det_symbol_productGram (hu _ hx)).2.1]
          rw [Real.sq_sqrt (by simp [productGram]; positivity)]
          simp [productGram]
          ring
        · simp only [SobolevData.energy, cylinderData, pairNorm]
          rw [Real.sq_sqrt (by positivity)]
          ring
      · exact ⟨0, le_rfl, 0, le_rfl, by simp [SobolevData.energy, selfDualNorm, h0 u p h],
          by simp [SobolevData.energy, pairNorm, h0 u p h]⟩
    obtain ⟨q, hq, r, hr, h1, h2⟩ := e
    refine ⟨?_, ?_⟩
    · show _ ≤ ((2 : NNReal) : ℝ) * _
      refine h1.le.trans ?_
      rw [show (cylinderData V g).valueNorm = fun u t => pairNorm g (u t) from rfl, h2]
      push_cast
      linarith
    · show _ ≤ ((2 : NNReal) : ℝ) * _
      refine h2.le.trans ?_
      rw [show S.valueNorm = selfDualNorm fun _ => G from rfl, h1]
      push_cast
      linarith

end EndFraming

end SingularInstanton
