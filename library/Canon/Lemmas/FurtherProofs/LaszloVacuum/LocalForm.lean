/-
A local function of the values of linear forms at the orbit of a vector is itself the value of one
linear form.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Canon.Lemmas.FurtherProofs.LaszloVacuum.LoopWords
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Transport

/-!
# Functions on the orbit of the loop group that are linear forms

Let `G` be an analytic function of the values of a linear form `T₀` at finitely many vectors that
the loops without poles kill, homogeneous of the degree that makes it a function of level `k`.  If
along `exp (b E t⁻¹)`, `E` the highest root matrix, it is a polynomial of bounded degree in `b`,
then near the unit its values on the orbit of the loop group are those of a linear form on the
integrable vacuum module of level `k`.

## Main definitions

* `LaszloVacuum.formsOver`, `LaszloVacuum.cylinder`: forms and functions over an open set of values.
* `LaszloVacuum.orbitOver`: the part of an orbit over an open set of values.

## Main results

* `LaszloVacuum.exists_dual_of_cylinder`.
-/

noncomputable section

open Finset LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module Topology
open CFT.Propagation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

section Forms

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type} {u : ι → W} {O : Set (ι → ℂ)}
  {G : (ι → ℂ) → ℂ}

/-- The linear forms whose values at the vectors `u` lie in `O`. -/
def formsOver (u : ι → W) (O : Set (ι → ℂ)) : Set (Dual ℂ W) :=
  {T | (fun r => T (u r)) ∈ O}

/-- The function `G` of the values at `u`, over `O`. -/
def cylinder (u : ι → W) (O : Set (ι → ℂ)) (G : (ι → ℂ) → ℂ) : Dual ℂ W → ℂ :=
  (formsOver u O).indicator fun T => G fun r => T (u r)

theorem cylinder_of_mem {T : Dual ℂ W} (hT : T ∈ formsOver u O) :
    cylinder u O G T = G fun r => T (u r) :=
  Set.indicator_of_mem hT _

variable [Fintype ι]

omit [Fintype ι] in
theorem isLineOpen_formsOver (hO : IsOpen O) : IsLineOpen (formsOver u O) := by
  intro T hT T'
  have h : Continuous fun ε : ℂ => fun r => (T + ε • T') (u r) := by
    refine continuous_pi fun r => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  refine h.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
  simpa [formsOver] using hT

theorem isPresentation_cylinder (hG : ∀ z ∈ O, AnalyticAt ℂ G z) :
    IsPresentation (formsOver u O) (cylinder u O G) u G :=
  fun _ hT => ⟨hG _ hT, cylinder_of_mem hT⟩

theorem cylinder_mem_homogeneousFunctions (hO : IsOpen O) (hG : ∀ z ∈ O, AnalyticAt ℂ G z) {c : ℂ}
    (hc : ∀ z ∈ O, fderiv ℂ G z z = c * G z) :
    cylinder u O G ∈ homogeneousFunctions (isLineOpen_formsOver (u := u) hO) c := by
  have h := isPresentation_cylinder (u := u) hG
  refine ⟨⟨ι, inferInstance, u, G, h⟩, fun T hT => Set.indicator_of_notMem hT _, ?_⟩
  ext T
  by_cases hT : T ∈ formsOver u O
  · rw [h.along_apply (isLineOpen_formsOver hO) 1 hT, Pi.smul_apply, cylinder_of_mem hT,
      smul_eq_mul]
    exact hc _ hT
  · rw [along_of_notMem hT, Pi.smul_apply, cylinder, Set.indicator_of_notMem hT, smul_zero]

end Forms

section Orbit

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : LevelModule hκ hκs ℓ W}
  (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : W),
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)
  {ι : Type} [Fintype ι] {u : ι → W} {O : Set (ι → ℂ)} {G : (ι → ℂ) → ℂ} {T₀ : Dual ℂ W}

/-- The linear forms of the orbit of `T₀` under the words of root loops that lie over `O`. -/
def orbitOver (u : ι → W) (O : Set (ι → ℂ)) (T₀ : Dual ℂ W) : Set (Dual ℂ W) :=
  {T | T ∈ formsOver u O ∧ ∃ a, T = T₀ ∘ₗ wordFlow hnil a}

theorem continuous_apply_flow {D : End ℂ W} (hD : ∀ v, ∃ n, (D ^ n) v = 0) (T : Dual ℂ W) (v : W) :
    Continuous fun b => T (flow hD b v) :=
  continuous_iff_continuousAt.2 fun b => (hasDerivAt_apply_flow hD T v b).continuousAt

omit [Fintype ι] in
theorem isFlowStable_orbitOver (hO : IsOpen O) : IsFlowStable hnil (orbitOver hnil u O T₀) := by
  rintro T ⟨hT, a, rfl⟩ i j h m
  have h1 : Continuous fun b => fun r => (T₀ ∘ₗ wordFlow hnil a) (flow (hnil i j h m) b (u r)) :=
    continuous_pi fun r => continuous_apply_flow _ _ _
  filter_upwards [h1.continuousAt.preimage_mem_nhds (hO.mem_nhds (by
    simp only [flow_zero]
    exact hT))] with b hb
  refine ⟨hb, a ++ [(⟨(i, j), h⟩, m, b)], ?_⟩
  rw [wordFlow_append, wordFlow, wordFlow, mul_one]
  rfl

/-- The values of successive derivatives of a polynomial. -/
theorem eq_eval_iterate_derivative {U : Set ℂ} (hU : IsOpen U) {p : ℕ → ℂ → ℂ}
    (hp : ∀ j, ∀ b ∈ U, HasDerivAt (p j) (p (j + 1) b) b) {P : Polynomial ℂ}
    (hP : ∀ b ∈ U, p 0 b = P.eval b) (j : ℕ) :
    ∀ b ∈ U, p j b = (Polynomial.derivative^[j] P).eval b := by
  induction j with
  | zero => exact hP
  | succ j ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    refine (hp j b hb).unique ((Polynomial.hasDerivAt _ b).congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds hb] with b' hb' using ih b' hb'

variable {hnil} in
/-- A power of a root loop kills a function that is a polynomial of smaller degree along its
flow. -/
theorem loopRep_pow_mem_vanishingFunctions {𝒯 : Set (Dual ℂ W)} (h𝒯 : IsFlowStable hnil 𝒯)
    {S : Set (Dual ℂ W)} {hS : IsLineOpen S} (h𝒯S : 𝒯 ⊆ S) {c : ℂ} (f : homogeneousFunctions hS c)
    {i j : Fin (n + 2)} (h : i ≠ j) (m : ℤ) {k : ℕ}
    (hf : ∀ T ∈ 𝒯, ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧
      ∀ᶠ b in 𝓝 (0 : ℂ), f.1 (T ∘ₗ flow (hnil i j h m) b) = P.eval b) :
    (loopRep ρ hS c (rootLoop hκ hκs i j h m) ^ (k + 1)) f ∈ vanishingFunctions hS c 𝒯 := by
  intro T hT
  obtain ⟨P, hPk, hP⟩ := hf T hT
  obtain ⟨U, hU, hUo, h0⟩ := mem_nhds_iff.1 (hP.and (h𝒯 T hT i j h m))
  have h1 := eq_eval_iterate_derivative hUo
    (p := fun l b => ((loopRep ρ hS c (rootLoop hκ hκs i j h m) ^ l) f).1
      (T ∘ₗ flow (hnil i j h m) b))
    (fun l b hb => by
      rw [pow_succ']
      refine ((loopRep ρ hS c (rootLoop hκ hκs i j h m) ^ l) f).2.1.hasDerivAt_flow hS _ ?_
      filter_upwards [hUo.mem_nhds hb] with b' hb' using h𝒯S (hU hb').2)
    (fun b hb => (hU hb).1) (k + 1) 0 h0
  rw [Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hPk), Polynomial.eval_zero,
    flow_zero] at h1
  exact h1

omit [Fintype ι] in
/-- Near the unit the orbit stays over an open set, also when one more factor is appended. -/
theorem exists_forall_mem_formsOver (hO : IsOpen O) (hT₀ : T₀ ∈ formsOver u O)
    (a : List ({p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} × ℤ × ℂ)) {i j : Fin (n + 2)}
    (h : i ≠ j) (m : ℤ) : ∃ δ > 0, ∀ τ b : ℂ, ‖τ‖ < δ → ‖b‖ < δ →
      (T₀ ∘ₗ wordFlow hnil (a.map fun f => (f.1, f.2.1, τ * f.2.2))) ∘ₗ flow (hnil i j h m) b ∈
        formsOver u O := by
  have h1 : Continuous fun t : ℂ × ℂ => fun r => T₀ (wordFlow hnil (a.map fun f =>
      (f.1, f.2.1, t.1 * f.2.2)) (flow (hnil i j h m) t.2 (u r))) := by
    refine continuous_pi fun r => ?_
    let L : List ({p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} × ℤ × (ℂ × ℂ → ℂ)) :=
      (a.map fun f => (f.1, f.2.1, fun t => t.1 * f.2.2)) ++ [(⟨(i, j), h⟩, m, fun t => t.2)]
    have h2 : Continuous fun t =>
        T₀ (wordFlow hnil (L.map fun f => (f.1, f.2.1, f.2.2 t)) (u r)) := by
      refine apply_wordFlow_mem hnil (continuousSubalgebra (α := ℂ × ℂ) (R := ℂ) (A := ℂ)) L
        (fun f hf => ?_) T₀ (u r)
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨f', -, rfl⟩ := List.mem_map.1 hf
        exact continuous_fst.mul continuous_const
      · rw [List.mem_singleton.1 hf]
        exact continuous_snd
    refine h2.congr fun t => ?_
    rw [List.map_append, wordFlow_append, List.map_map, List.map_singleton, wordFlow, wordFlow,
      mul_one, End.mul_apply]
    rfl
  have h2 := h1.continuousAt.preimage_mem_nhds (x := (0 : ℂ × ℂ)) (hO.mem_nhds (by
    simp only [Prod.fst_zero, Prod.snd_zero, wordFlow_map_zero, flow_zero]
    exact hT₀))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨δ, hδ, fun τ b hτ hb' => hb (?_ : (τ, b) ∈ _)⟩
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt hτ hb'

variable {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ' : LevelModule hκ hκs (k : ℂ) M}

-- the values of the function module are compared with those of the functions by unfolding
set_option maxHeartbeats 400000 in
/-- **Local functions of level `k` on the orbit are linear forms.**  An analytic function of the
values of `T₀` at vectors killed by the loops without poles, homogeneous of the degree that makes it
a function of level `k` and polynomial of bounded degree along `exp (b E t⁻¹)`, is near the unit
the value of a linear form at the orbit of the vacuum vector of level `k`.  A loop that multiplies
`T₀` by a number multiplies this form by a multiple of it. -/
theorem exists_dual_of_cylinder (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
    (hρ : IsSmoothModule ρ) {v : M} (hv : v ≠ 0)
    (hker : ∀ f, VanishesBelow 0 f → ∀ x, op ρ' f x v = 0)
    (hgen : ∀ S : Submodule ℂ M, v ∈ S → (∀ X, ∀ w ∈ S, ρ'.toLieHom X w ∈ S) → S = ⊤)
    (hnil' : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (ρ'.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)
    (hO : IsOpen O) (hG : ∀ z ∈ O, AnalyticAt ℂ G z) {c : ℂ}
    (hc : ∀ z ∈ O, fderiv ℂ G z z = c * G z)
    (hℓ : ℓ * c = k) (hu : ∀ r f, VanishesBelow 0 f → ∀ x, op ρ f x (u r) = 0)
    (hT₀ : T₀ ∈ formsOver u O) (d : ℕ)
    (hdeg : ∀ T ∈ orbitOver hnil u O T₀, ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ᶠ b in 𝓝 (0 : ℂ),
      (G fun r => T (flow (hnil 0 (Fin.last (n + 1)) Fin.last_pos.ne (-1)) b (u r))) = P.eval b) :
    ∃ ψ : Dual ℂ M,
      (∀ a : List ({p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} × ℤ × ℂ), ∀ᶠ τ in 𝓝 (0 : ℂ),
        ψ (wordFlow hnil' (a.map fun f => (f.1, f.2.1, τ * f.2.2)) v) =
        G fun r => T₀ (wordFlow hnil (a.map fun f => (f.1, f.2.1, τ * f.2.2)) (u r))) ∧
      ∀ (l : LaurentSeries ℂ ⊗[ℂ] sl (Fin (n + 2)) ℂ) (μ : ℂ),
        T₀ ∘ₗ ρ.toLieHom (loop hκ hκs l) = μ • T₀ →
          ψ ∘ₗ ρ'.toLieHom (loop hκ hκs l) = (μ * c) • ψ := by
  set S := formsOver u O
  set 𝒯 := orbitOver hnil u O T₀
  have hS : IsLineOpen S := isLineOpen_formsOver hO
  have h𝒯 : IsFlowStable hnil 𝒯 := isFlowStable_orbitOver hnil hO
  have h𝒯S : 𝒯 ⊆ S := fun T hT => hT.1
  let f : homogeneousFunctions hS c := ⟨cylinder u O G, cylinder_mem_homogeneousFunctions hO hG hc⟩
  set π := functionModule htr hρ h𝒯 hS h𝒯S hℓ
  have hT₀𝒯 : T₀ ∈ 𝒯 := ⟨hT₀, [], rfl⟩
  have hfker : ∀ s, VanishesBelow 0 s → ∀ x, op π s x (Submodule.Quotient.mk f) = 0 := by
    intro s hs x
    have h1 : loopRep ρ hS c (loop hκ hκs (s ⊗ₜ x)) f = 0 := by
      refine Subtype.ext (funext fun T => ?_)
      by_cases hT : T ∈ S
      · exact ((isPresentation_cylinder hG).along_apply hS _ hT).trans
          ((congrArg (fderiv ℂ G fun r => T (u r)) (funext fun r =>
            (congrArg T (hu r s hs x)).trans (map_zero T))).trans (map_zero _))
      · exact along_of_notMem hT
    exact (congrArg (Submodule.mkQ _) h1).trans (map_zero _)
  have hsing : (π.toLieHom (rootLoop hκ hκs 0 (Fin.last (n + 1)) Fin.last_pos.ne (-1)) ^ (d + 1))
      (Submodule.Quotient.mk f) = 0 := by
    have h1 : ∀ l : ℕ, (π.toLieHom (rootLoop hκ hκs 0 (Fin.last (n + 1)) Fin.last_pos.ne (-1)) ^ l)
        (Submodule.Quotient.mk f) = Submodule.Quotient.mk ((loopRep ρ hS c
          (rootLoop hκ hκs 0 (Fin.last (n + 1)) Fin.last_pos.ne (-1)) ^ l) f) := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih => rw [pow_succ', pow_succ', End.mul_apply, ih]; rfl
    rw [h1]
    refine (Submodule.Quotient.mk_eq_zero _).2
      (loopRep_pow_mem_vanishingFunctions h𝒯 h𝒯S f _ _ fun T hT => ?_)
    obtain ⟨P, hPk, hP⟩ := hdeg T hT
    refine ⟨P, hPk, ?_⟩
    filter_upwards [hP, h𝒯 T hT 0 (Fin.last (n + 1)) Fin.last_pos.ne (-1)] with b hb hb'
    exact (cylinder_of_mem hb'.1).trans hb
  have hone : VanishesBelow 0 (1 : LaurentSeries ℂ) := fun j hj => by
    rw [HahnSeries.coeff_one, if_neg hj.ne]
  obtain ⟨Φ, hΦv, hΦ⟩ := exists_hom_of_integrable htr 0 hv
    (fun s x hs => hker s (fun j hj => hs j hj.le) x) (fun i j h _ => hker 1 hone _)
    (fun i => (hker 1 hone _).trans (zero_smul ℂ v).symm) hgen hnil' π
    (fun s x hs => hfker s (fun j hj => hs j hj.le) x) (fun i j h _ => hfker 1 hone _)
    (fun i => (hfker 1 hone _).trans (zero_smul ℂ _).symm)
    (fun i => ⟨1, by rw [pow_one, rootLoop_zero]; exact hfker 1 hone _⟩) ⟨d + 1, hsing⟩
  refine ⟨valueAt hS c hT₀𝒯 ∘ₗ Φ, fun a => ?_, fun l μ hl => ?_⟩
  · have key : ∀ᶠ τ in 𝓝 (0 : ℂ), ∃ hT : T₀ ∘ₗ wordFlow hnil (a.map fun f =>
        (f.1, f.2.1, τ * f.2.2)) ∈ 𝒯, ∀ w, valueAt hS c hT (Φ w) =
          valueAt hS c hT₀𝒯 (Φ (wordFlow hnil' (a.map fun f => (f.1, f.2.1, τ * f.2.2)) w)) := by
      induction a using List.reverseRecOn with
      | nil => exact Filter.Eventually.of_forall fun τ => ⟨hT₀𝒯, fun w => rfl⟩
      | append_singleton a x ih =>
        obtain ⟨δ, hδ, hmem⟩ := exists_forall_mem_formsOver hnil hO hT₀ a x.1.2 x.2.1
        have h1 : ∀ᶠ τ in 𝓝 (0 : ℂ), τ * x.2.2 ∈ Metric.ball (0 : ℂ) δ :=
          (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (by simpa using hδ))
        filter_upwards [ih, h1, Metric.ball_mem_nhds (0 : ℂ) hδ] with τ ⟨hT, hτ⟩ h2 h3
        have hr : ∀ b ∈ Metric.ball (0 : ℂ) δ, (T₀ ∘ₗ wordFlow hnil (a.map fun f =>
            (f.1, f.2.1, τ * f.2.2))) ∘ₗ flow (hnil x.1.1.1 x.1.1.2 x.1.2 x.2.1) b ∈ 𝒯 := by
          refine fun b hb => ⟨hmem τ b (mem_ball_zero_iff.1 h3) (mem_ball_zero_iff.1 hb),
            (a.map fun f => (f.1, f.2.1, τ * f.2.2)) ++ [(x.1, x.2.1, b)], ?_⟩
          rw [wordFlow_append, wordFlow, wordFlow, mul_one]
          rfl
        have h4 := valueAt_flow htr hρ hnil' h𝒯 hS h𝒯S hℓ hΦ x.1.2 x.2.1 hT hr h2
        have h5 : T₀ ∘ₗ wordFlow hnil ((a ++ [x]).map fun f => (f.1, f.2.1, τ * f.2.2)) =
            (T₀ ∘ₗ wordFlow hnil (a.map fun f => (f.1, f.2.1, τ * f.2.2))) ∘ₗ
              flow (hnil x.1.1.1 x.1.1.2 x.1.2 x.2.1) (τ * x.2.2) := by
          rw [List.map_append, wordFlow_append, List.map_singleton, wordFlow, wordFlow, mul_one]
          rfl
        simp only [h5]
        refine ⟨hr _ h2, fun w => (h4 w).trans ((hτ _).trans ?_)⟩
        rw [List.map_append, wordFlow_append, List.map_singleton, wordFlow, wordFlow, mul_one]
        rfl
    filter_upwards [key] with τ ⟨hT, hτ⟩
    refine (hτ v).symm.trans ?_
    rw [hΦv]
    exact cylinder_of_mem hT.1
  · have hΦl : ∀ l w, Φ (ρ'.toLieHom (loop hκ hκs l) w) = π.toLieHom (loop hκ hκs l) (Φ w) := by
      intro l w
      induction l using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul s x => exact hΦ s x w
      | add l l' hl hl' => simp only [map_add, LinearMap.add_apply, hl, hl']
    ext w
    obtain ⟨f', hf'⟩ := Submodule.mkQ_surjective _ (Φ w)
    have h1 : along S (ρ.toLieHom (loop hκ hκs l)) f'.1 T₀ = μ * (c * f'.1 T₀) := by
      have h2 : along S (ρ.toLieHom (loop hκ hκs l)) f'.1 T₀ = along S (μ • 1) f'.1 T₀ := by
        rw [along, along, Set.indicator_of_mem hT₀, Set.indicator_of_mem hT₀, hl,
          show T₀ ∘ₗ (μ • 1) = μ • T₀ from LinearMap.ext fun w => by simp]
      have h3 := congrArg (fun A => (A f').1 T₀) (map_smul (fieldRep hS c) μ 1)
      exact h2.trans (h3.trans (congrArg (μ * ·) (congrFun f'.2.2.2 T₀)))
    change valueAt hS c hT₀𝒯 (Φ _) = μ * c * valueAt hS c hT₀𝒯 (Φ w)
    rw [hΦl, ← hf', mul_assoc]
    exact h1

end Orbit

end LaszloVacuum

end
