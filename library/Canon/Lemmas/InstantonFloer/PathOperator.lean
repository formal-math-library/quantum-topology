/-
The operator of a path of connections on the zero section, the zero section among the decaying
sections, and the evaluation forms under change of sign.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.Instanton

/-!
# The zero section

The operators `d/dt + K^{s(t)}_{B(t)}` of the Floer complex carry the zero section to zero, the
zero section is a smooth decaying section, and the evaluation forms are closed under change of
sign.  These are the facts about the analytic operators that the signs of their framings need.
-/

open scoped Quaternion RealInnerProductSpace

namespace SingularInstanton

/-- The extended Hessian of a perturbed functional carries the zero pair to zero. -/
theorem perturbedHessian_zero (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (B : Form) :
    perturbedHessian V G f B 0 = 0 := by
  rw [perturbedHessian, extendedHessian_zero]
  refine Prod.ext (by simp) (funext fun a => funext fun x => ?_)
  simp [starTwo]

/-- The complex structure carries the zero pair to zero. -/
theorem complexStructure_zero (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) : complexStructure G v 0 = 0 := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [complexStructure]
  · simp [complexStructure, starTwo]

/-- The operator `K^s_B` carries the zero pair to zero. -/
theorem deformedHessian_zero (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (s : ℝ) (B : Form) : deformedHessian V G f v s B 0 = 0 := by
  simp [deformedHessian, perturbedHessian_zero, complexStructure_zero]

/-- The operator `d/dt + K^{s(t)}_{B(t)}` carries the zero section to zero. -/
theorem pathOperator_zero (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (B : ℝ → Form) (s : ℝ → ℝ) : pathOperator V G f v B s 0 = 0 := by
  funext t
  have h : timeDeriv (0 : PairPath) t = 0 := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [timeDeriv]
  rw [pathOperator, Pi.zero_apply, h, deformedHessian_zero, add_zero]
  refine Prod.ext ?_ (funext fun a => ?_) <;> simp [restrict]

/-- The zero section is a smooth decaying section. -/
theorem zero_mem_sections (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) :
    (0 : PairPath) ∈ sections V G A₀ :=
  ⟨contDiffOn_const, fun _ => contDiffOn_const,
    fun _ _ => ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, isExpSmall_zero V G A₀ Set.univ⟩

/-- The zero section is a weighted section. -/
theorem zero_mem_weightedSections (V : Set ℍ[ℝ]) (G : Gram) :
    (0 : PairPath) ∈ weightedSections V G :=
  ⟨contDiffOn_const, fun _ => contDiffOn_const,
    fun _ _ => ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨1, one_pos, 0, fun t _ x _ => by simp [pairNorm]⟩,
    fun η _ => ⟨0, fun t _ x _ => by simp [pairNorm]⟩⟩

/-- The evaluation forms are closed under change of sign. -/
theorem neg_mem_evalForms {V : Set ℍ[ℝ]} {q : PairPath → ℝ} (hq : q ∈ evalForms V) :
    (fun u => -q u) ∈ evalForms V := by
  obtain ⟨p, w, hp, rfl⟩ := hq
  refine ⟨p, (-w.1, fun a => -w.2 a), hp, funext fun u => ?_⟩
  simp only [inner_neg_right, Finset.sum_neg_distrib]
  ring

end SingularInstanton
