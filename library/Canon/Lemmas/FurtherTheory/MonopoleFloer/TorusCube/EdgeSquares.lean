/-
The signs of the four edges of a square on which two components of the one-form change their signs.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.KernelSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossingBorders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Rates
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Squares

/-!
# Squares of edges of the cube

On a square of the cube of critical points two components of the one-form change their signs, in
both orders.  One border frames the linearised equation for all pairs of times at which they do so.
Its relative signs to the borders of the edges give the product of the signs of the four edges.

## Main definitions

* `TorusCube.edgeBorder`: the border along an edge.
* `TorusCube.edgeSign`: the sign `-1` of the edges between unstable classes.
* `TorusCube.squareRate`: the coefficient of the normal equation at a point of a square.

## Main results

* `TorusCube.mul_signs_edgeBorder`: the product of the signs of the four edges, from the sign of a
  transport.
* `TorusCube.eventually_mul_signs_edgeBorder`: the same for coherent signs.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten
open SingularInstanton (Border relSign relSign_comm TransportSign)
open FloerAnalysis.Orientation (relSign_trans relSign_append_comm)
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open Manifold.FlatTorus
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β s : ℝ} {q : ℍ[ℝ]} {m : ℝ → Fin 3 → ℝ}

section Paths

/-- The variation of the component `i` of the one-form by `y`. -/
private def formPath (i : Fin 3) (y : ℝ → ℝ) : ExtendedPath (FlatTorus 3) :=
  constantPath fun t => (0, Pi.single i (y t), 0)

/-- The variation of the spinor by `z q`. -/
private def normalPath (q : ℍ[ℝ]) (z : ℝ → ℝ) : ExtendedPath (FlatTorus 3) :=
  constantPath fun t => (0, 0, z t • q)

/-- The variations in terms of the unknowns of the borders. -/
private theorem normalPath_eq_neg (z : ℝ → ℝ) : normalPath q z =
    -((fun t => (0, (0, fun _ => -z t • q))) : ExtendedPath (FlatTorus 3)) :=
  funext fun t => Prod.ext (funext fun _ => neg_zero.symm) (Prod.ext (funext fun _ => neg_zero.symm)
    (funext fun _ => by
      show z t • q = -(-z t • q)
      module))

private theorem formPath_mem {i : Fin 3} {y : ℝ → ℝ} (hy : IsSlow y) :
    formPath i y ∈ slowPaths (FlatTorus 3) 0 :=
  constantPath_mem (hy.of_le (contDiff_const.prodMk (((ContinuousLinearMap.single ℝ
    (fun _ : Fin 3 => ℝ) i).contDiff.comp hy.contDiff).prodMk contDiff_const)) 1 fun t => by
      simp [Prod.norm_def, Pi.norm_single])

variable (hq : ‖q‖ = 1) (hs : unitI * q * unitI = s • q)
include hq

private theorem normalPath_mem {z : ℝ → ℝ} (hz : IsSlow z) :
    normalPath q z ∈ slowPaths (FlatTorus 3) 0 :=
  constantPath_mem (hz.of_le (contDiff_const.prodMk (contDiff_const.prodMk
    (hz.contDiff.smul contDiff_const))) 1 fun t => by simp [Prod.norm_def, norm_smul, hq])

/-- The equation for the variations of the one-form. -/
private theorem cubeOperator_formPath {i : Fin 3} {y : ℝ → ℝ} (hy : ContDiff ℝ ∞ y)
    (h : ∀ t, HasDerivAt y (-(4 * m t i * y t)) t) :
    cubeOperator ν β m (fun _ => q) (formPath i y) = 0 := by
  have h1 : ContDiff ℝ ∞ fun t => ((0, Pi.single i (y t), 0) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    contDiff_const.prodMk (((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) i).contDiff.comp
      hy).prodMk contDiff_const)
  refine (cubeOperator_constantPath (fun _ => hq) h1).trans
    ((congrArg constantPath (funext fun t => ?_)).trans (map_zero _))
  have h2 := (hasDerivAt_const t (0 : ℝ)).prodMk (((ContinuousLinearMap.single ℝ
    (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t (h t)).prodMk
      (hasDerivAt_const t (0 : ℍ[ℝ])))
  refine (congrArg (· + _) h2.deriv).trans (Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_))
  · simp [constantHessian]
  · by_cases hj : j = i
    · subst hj
      simp [constantHessian]
    · simp [constantHessian, hj]
  · simp [constantHessian]

include hs

/-- The equation for the variations of the spinor. -/
private theorem cubeOperator_normalPath {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) {g : ℝ → ℝ}
    (h : ∀ t, HasDerivAt z (g t - (s + ν ⬝ᵥ m t + β) * z t) t) :
    cubeOperator ν β m (fun _ => q) (normalPath q z) = normalPath q g := by
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have h1 : ContDiff ℝ ∞ fun t => ((0, 0, z t • q) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    contDiff_const.prodMk (contDiff_const.prodMk (hz.smul contDiff_const))
  refine (cubeOperator_constantPath (fun _ => hq) h1).trans
    (congrArg constantPath (funext fun t => ?_))
  have h2 := (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : Fin 3 → ℝ)).prodMk
    ((h t).smul_const q))
  refine (congrArg (· + _) h2.deriv).trans (Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_))
  · simp [constantHessian, real_inner_smul_right, real_inner_comm, inner_self_mul_unitI]
  · simp [constantHessian]
  · simp only [constantHessian, hs, real_inner_smul_right, real_inner_smul_left, hqq,
      mul_smul_comm, smul_mul_assoc, Prod.snd_add]
    match_scalars <;> ring

end Paths

section Values

/-- The equation of the borders for the component `k` of the one-form. -/
private def component (k : Fin 3) (t : ℝ) (v : ExtendedPath (FlatTorus 3)) : ℝ :=
  Pi.single k 1 ⬝ᵥ (v t).2.1 0 + ⟪(0 : ℍ[ℝ]), (v t).2.2 0⟫

/-- The equation of the borders for the radius. -/
private def radius (q : ℍ[ℝ]) (t : ℝ) (v : ExtendedPath (FlatTorus 3)) : ℝ :=
  (0 : Fin 3 → ℝ) ⬝ᵥ (v t).2.1 0 + ⟪-q, (v t).2.2 0⟫

private theorem component_formPath (k i : Fin 3) (t : ℝ) (y : ℝ → ℝ) :
    component k t (formPath i y) = if k = i then y t else 0 := by
  show Pi.single k 1 ⬝ᵥ Pi.single i (y t) + ⟪(0 : ℍ[ℝ]), 0⟫ = _
  by_cases h : k = i <;> simp [h]

private theorem component_normalPath (k : Fin 3) (t : ℝ) (z : ℝ → ℝ) :
    component k t (normalPath q z) = 0 := by
  show Pi.single k 1 ⬝ᵥ (0 : Fin 3 → ℝ) + ⟪(0 : ℍ[ℝ]), z t • q⟫ = _
  simp

private theorem radius_formPath (i : Fin 3) (t : ℝ) (y : ℝ → ℝ) :
    radius q t (formPath i y) = 0 := by
  show (0 : Fin 3 → ℝ) ⬝ᵥ Pi.single i (y t) + ⟪-q, 0⟫ = _
  simp

private theorem radius_normalPath (hq : ‖q‖ = 1) (t : ℝ) (z : ℝ → ℝ) :
    radius q t (normalPath q z) = -z t := by
  show (0 : Fin 3 → ℝ) ⬝ᵥ (0 : Fin 3 → ℝ) + ⟪-q, z t • q⟫ = _
  simp [real_inner_smul_right, hq]

end Values

/-- The border along an edge of the cube on which the component `k` of the one-form changes its
sign and the coefficient of the normal equation moves from `a` to `b`. -/
def edgeBorder (χ : ℝ → ℝ) (q : ℍ[ℝ]) (k : Fin 3) (a b : ℝ) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  if 0 < a ∧ b < 0 then cubeBorder ![χ] (fun _ => q) ![(Pi.single k 1, 0)]
  else if a < 0 ∧ 0 < b then cubeBorder ![] (fun _ => q) ![(Pi.single k 1, 0), (0, -q)]
  else cubeBorder ![] (fun _ => q) ![(Pi.single k 1, 0)]

/-- The border for two components that change their signs. -/
private def squareBorder (χ : ℝ → ℝ) (q : ℍ[ℝ]) (i j : Fin 3) (a b : ℝ) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  if 0 < a ∧ b < 0 then cubeBorder ![χ] (fun _ => q) ![(Pi.single i 1, 0), (Pi.single j 1, 0)]
  else if a < 0 ∧ 0 < b then
    cubeBorder ![] (fun _ => q) ![(Pi.single i 1, 0), (Pi.single j 1, 0), (0, -q)]
  else cubeBorder ![] (fun _ => q) ![(Pi.single i 1, 0), (Pi.single j 1, 0)]

/-- The border frames the equation. -/
private def Frames (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ) (q : ℍ[ℝ])
    (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) : Prop :=
  b.IsFraming (cubeOperator ν β m fun _ => q) (slowPaths (FlatTorus 3) 0)
    (slowPaths (FlatTorus 3) 0) (evalForms (FlatTorus 3))

private theorem ext_two {f g : Fin 2 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

private theorem ext_three {f g : Fin 3 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g :=
  funext (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩)

section Corner

variable (hq : ‖q‖ = 1) (hs : unitI * q * unitI = s • q) {i j : Fin 3} (hij : i ≠ j) {σ : ℝ}
  {y₁ y₂ y₃ χ : ℝ → ℝ} {a b c a₁ a₂ b₁ b₂ : ℝ}
  (r₁ : HasRatesAt (fun t => 4 * m t i) y₁ a₁ b₁) (ha₁ : a₁ < 0) (hb₁ : 0 < b₁)
  (r₂ : HasRatesAt (fun t => 4 * m t j) y₂ a₂ b₂) (ha₂ : a₂ < 0) (hb₂ : 0 < b₂)
  (r₃ : HasRatesAt (fun t => s + ν ⬝ᵥ m t + β) y₃ a b)
  (hD : IsLinearMap ℝ fun u : slowPaths (FlatTorus 3) 0 => cubeOperator ν β m (fun _ => q) u)

include hq hs r₃ hD in
/-- Two unknowns: the one differs from a positive multiple of the other by an element of the
range. -/
private theorem exists_sub_unknown (ha : 0 < a) (hb : b < 0) {χ' : ℝ → ℝ} (hχ : IsSlow χ)
    (hχ' : IsSlow χ') (h0 : ∀ t, 0 ≤ χ t) (h1 : χ ≠ 0) (h0' : ∀ t, 0 ≤ χ' t) (h1' : χ' ≠ 0) :
    ∃ (u : ExtendedPath (FlatTorus 3)) (ρ : ℝ), u ∈ slowPaths (FlatTorus 3) 0 ∧ 0 < ρ ∧
      cubeOperator ν β m (fun _ => q) u = (fun t => (0, (0, fun _ => -χ' t • q))) -
        ρ • ((fun t => (0, (0, fun _ => -χ t • q))) : ExtendedPath (FlatTorus 3)) := by
  obtain ⟨κ, z, hκ, hz, hz'⟩ := r₃.exists_sub h0 ha hb hχ h1 hχ' h0' h1'
  have h2 := normalPath_mem hq hz
  refine ⟨-normalPath q z, κ, Submodule.neg_mem _ h2, hκ, (hD.map_neg ⟨_, h2⟩).trans
    ((congrArg _ (cubeOperator_normalPath hq hs hz.contDiff hz')).trans
      (funext fun t => Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_)
        (funext fun _ => ?_))))⟩
  · exact neg_zero.trans (by simp)
  · exact neg_zero.trans (by simp)
  · show -((χ' t - κ * χ t) • q) = -χ' t • q - κ • (-χ t • q)
    module

include hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD

/-- The kernel is spanned by two variations of the one-form. -/
private theorem relSign_two {N : ℕ} {ψ ψ' u : Fin N → ExtendedPath (FlatTorus 3)} {ρ : Fin N → ℝ}
    (hu : ∀ j, u j ∈ slowPaths (FlatTorus 3) 0 ∧ 0 < ρ j ∧
      cubeOperator ν β m (fun _ => q) (u j) = ψ j - ρ j • ψ' j)
    {M M' : Matrix (Fin 2) (Fin N) ℝ} {Q Q' : ExtendedPath (FlatTorus 3) → Fin 2 → ℝ}
    (hQ : ∀ v, Q v = ![component j 0 v, component i σ v])
    (hQ' : ∀ v, Q' v = ![component i 0 v, component j 0 v])
    (hE : Frames ν β m q ⟨N, 2, ψ, Q, M⟩) (hG : Frames ν β m q ⟨N, 2, ψ', Q', M'⟩) :
    relSign (cubeOperator ν β m fun _ => q) (slowPaths (FlatTorus 3) 0) (slowPaths (FlatTorus 3) 0)
      (evalForms (FlatTorus 3)) ⟨N, 2, ψ, Q, M⟩ ⟨N, 2, ψ', Q', M'⟩ = -1 := by
  have p₁ := mul_pos (r₁.pos σ) (r₂.pos 0)
  have p₂ := mul_pos (r₁.pos 0) (r₂.pos 0)
  have e₁ : Matrix.det (.of fun l k => Q (![formPath i y₁, formPath j y₂] k) l) =
      -(y₁ σ * y₂ 0) := by
    simp [Matrix.det_fin_two, hQ, component_formPath, hij, hij.symm, mul_comm]
  have e₂ : Matrix.det (.of fun l k => Q' (![formPath i y₁, formPath j y₂] k) l) =
      y₁ 0 * y₂ 0 := by
    simp [Matrix.det_fin_two, hQ', component_formPath, hij, hij.symm]
  have h := relSign_mul_sign_det hD (v := ![formPath i y₁, formPath j y₂])
    (Fin.forall_fin_two.2 ⟨⟨formPath_mem (r₁.isSlow_self ha₁ hb₁),
      cubeOperator_formPath hq r₁.contDiff r₁.hasDerivAt⟩, formPath_mem (r₂.isSlow_self ha₂ hb₂),
      cubeOperator_formPath hq r₂.contDiff r₂.hasDerivAt⟩) hu (e₂.trans_ne p₂.ne') hE hG
  rw [e₁, e₂, sign_pos p₂, sign_neg (neg_lt_zero.2 p₁)] at h
  simpa using h

/-- The kernel is spanned by two variations of the one-form, and there is one unknown more on the
one side. -/
private theorem relSign_unknown {z : ℝ → ℝ} (hz : IsSlow z)
    {ψ : Fin 1 → ExtendedPath (FlatTorus 3)} {ψ' : Fin 0 → ExtendedPath (FlatTorus 3)}
    {M : Matrix (Fin 3) (Fin 1) ℝ} {M' : Matrix (Fin 2) (Fin 0) ℝ}
    {Q : ExtendedPath (FlatTorus 3) → Fin 3 → ℝ} {Q' : ExtendedPath (FlatTorus 3) → Fin 2 → ℝ}
    (hE : Frames ν β m q ⟨1, 3, ψ, Q, M⟩) (hG : Frames ν β m q ⟨0, 2, ψ', Q', M'⟩)
    (dz : cubeOperator ν β m (fun _ => q) (normalPath q z) = -ψ 0) (hM : ∀ l, M l 0 = 0)
    (hQ : (∀ v, Q v = ![component j 0 v, component i σ v, radius q σ v]) ∧ z σ < 0 ∨
      (∀ v, Q v = ![component j 0 v, radius q 0 v, component i σ v]) ∧ 0 < z 0)
    (hQ' : ∀ v, Q' v = ![component i 0 v, component j 0 v]) :
    relSign (cubeOperator ν β m fun _ => q) (slowPaths (FlatTorus 3) 0) (slowPaths (FlatTorus 3) 0)
      (evalForms (FlatTorus 3)) ⟨1, 3, ψ, Q, M⟩ ⟨0, 2, ψ', Q', M'⟩ = -1 := by
  obtain rfl : M = 0 := Matrix.ext fun l k => by rw [Subsingleton.elim k 0, hM, Matrix.zero_apply]
  let v := ![formPath i y₁, formPath j y₂, normalPath q z]
  have p₁ := mul_pos (r₁.pos σ) (r₂.pos 0)
  have p₂ := mul_pos (r₁.pos 0) (r₂.pos 0)
  have hv (k) : v k ∈ slowPaths (FlatTorus 3) 0 := by
    fin_cases k
    exacts [formPath_mem (r₁.isSlow_self ha₁ hb₁), formPath_mem (r₂.isSlow_self ha₂ hb₂),
      normalPath_mem hq hz]
  have hA (k) : cubeOperator ν β m (fun _ => q) (v k) =
      ∑ l, (!![0, 0, -1] : Matrix (Fin 1) (Fin 3) ℝ) l k • ψ l := by
    fin_cases k
    · simpa [v] using cubeOperator_formPath hq r₁.contDiff r₁.hasDerivAt
    · simpa [v] using cubeOperator_formPath hq r₂.contDiff r₂.hasDerivAt
    · simpa [v] using dz
  have e₂ : extendedDet (⟨0, 2, ψ', Q', M'⟩ : Border _ (ExtendedPath (FlatTorus 3))) v
      !![0, 0, -1] 0 rfl = -(y₁ 0 * y₂ 0) := by
    have h : Matrix.of (fun l k => Q' (v k) l) = !![y₁ 0, 0, 0; 0, y₂ 0, 0] := by
      ext l k
      fin_cases l <;> fin_cases k <;>
        simp [v, hQ', component_formPath, component_normalPath, hij, hij.symm]
    refine (congrArg Matrix.det (?_ : _ = !![0, 0, -1; y₁ 0, 0, 0; 0, y₂ 0, 0])).trans ?_
    · change Matrix.submatrix (Matrix.fromBlocks _ _ (.of fun l k => Q' (v k) l) _) _ _ = _
      rw [h]
      ext l k
      fin_cases l <;> fin_cases k <;> rfl
    · simp [Matrix.det_fin_three]
  have e₁ : 0 < extendedDet (⟨1, 3, ψ, Q, 0⟩ : Border _ (ExtendedPath (FlatTorus 3))) v
      !![0, 0, -1] !![1] rfl := by
    change 0 < (Matrix.submatrix (Matrix.fromBlocks _ _ (.of fun l k => Q (v k) l) _) _ _).det
    rcases hQ with ⟨hQ, h0⟩ | ⟨hQ, h0⟩
    · have h : Matrix.of (fun l k => Q (v k) l) = !![0, y₂ 0, 0; y₁ σ, 0, 0; 0, 0, -z σ] := by
        ext l k
        fin_cases l <;> fin_cases k <;> simp [v, hQ, component_formPath, component_normalPath,
          radius_formPath, radius_normalPath hq, hij, hij.symm]
      refine (mul_pos p₁ (neg_pos.2 h0)).trans_eq (Eq.trans ?_ (congrArg Matrix.det
        (?_ : !![0, 0, -1, 1; 0, y₂ 0, 0, 0; y₁ σ, 0, 0, 0; 0, 0, -z σ, 0] = _)))
      · rw [Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
        ring
      · rw [h]
        ext l k
        fin_cases l <;> fin_cases k <;> rfl
    · have h : Matrix.of (fun l k => Q (v k) l) = !![0, y₂ 0, 0; 0, 0, -z 0; y₁ σ, 0, 0] := by
        ext l k
        fin_cases l <;> fin_cases k <;> simp [v, hQ, component_formPath, component_normalPath,
          radius_formPath, radius_normalPath hq, hij, hij.symm]
      refine (mul_pos p₁ h0).trans_eq (Eq.trans ?_ (congrArg Matrix.det
        (?_ : !![0, 0, -1, 1; 0, y₂ 0, 0, 0; 0, 0, -z 0, 0; y₁ σ, 0, 0, 0] = _)))
      · rw [Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
        ring
      · rw [h]
        ext l k
        fin_cases l <;> fin_cases k <;> rfl
  have h := relSign_mul_sign_extendedDet hD hE hG hv hA (C := !![1]) (C' := 0)
    (fun (l : Fin 1) => ?_) (fun l => l.elim0) rfl rfl (e₂.trans_ne (neg_ne_zero.2 p₂.ne'))
  · rw [e₂, sign_neg (neg_lt_zero.2 p₂), sign_pos e₁] at h
    simpa [neg_eq_iff_eq_neg] using h
  · rw [Subsingleton.elim l 0]
    exact (by simp : ψ 0 = ∑ i : Fin 1, (!![1] : Matrix (Fin 1) (Fin 1) ℝ) i 0 • ψ i)

include hs r₃

/-- The kernel contains a variation of the radius. -/
private theorem relSign_three (ha : a < 0) (hb : 0 < b)
    {ψ ψ' : Fin 0 → ExtendedPath (FlatTorus 3)} {M M' : Matrix (Fin 3) (Fin 0) ℝ}
    {Q Q' : ExtendedPath (FlatTorus 3) → Fin 3 → ℝ} {ε : ℤ}
    (hQ : (∀ v, Q v = ![component j 0 v, component i σ v, radius q σ v]) ∧ ε = -1 ∨
      (∀ v, Q v = ![component j 0 v, radius q 0 v, component i σ v]) ∧ ε = 1)
    (hQ' : ∀ v, Q' v = ![component i 0 v, component j 0 v, radius q 0 v])
    (hE : Frames ν β m q ⟨0, 3, ψ, Q, M⟩) (hG : Frames ν β m q ⟨0, 3, ψ', Q', M'⟩) :
    relSign (cubeOperator ν β m fun _ => q) (slowPaths (FlatTorus 3) 0) (slowPaths (FlatTorus 3) 0)
      (evalForms (FlatTorus 3)) ⟨0, 3, ψ, Q, M⟩ ⟨0, 3, ψ', Q', M'⟩ = ε := by
  let v := ![formPath i y₁, formPath j y₂, normalPath q y₃]
  have hv (k) : v k ∈ slowPaths (FlatTorus 3) 0 ∧ cubeOperator ν β m (fun _ => q) (v k) = 0 := by
    fin_cases k
    · exact ⟨formPath_mem (r₁.isSlow_self ha₁ hb₁),
        cubeOperator_formPath hq r₁.contDiff r₁.hasDerivAt⟩
    · exact ⟨formPath_mem (r₂.isSlow_self ha₂ hb₂),
        cubeOperator_formPath hq r₂.contDiff r₂.hasDerivAt⟩
    · refine ⟨normalPath_mem hq (r₃.isSlow_self ha hb),
        (cubeOperator_normalPath (g := 0) hq hs r₃.contDiff fun t => ?_).trans ?_⟩
      · exact (r₃.hasDerivAt t).congr_deriv (by simp)
      · exact funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun _ => zero_smul _ _))
  have p₁ := mul_pos (r₁.pos σ) (r₂.pos 0)
  have p₂ := mul_pos (mul_pos (r₁.pos 0) (r₂.pos 0)) (r₃.pos 0)
  have e₂ : Matrix.det (.of fun l k => Q' (v k) l) = -(y₁ 0 * y₂ 0 * y₃ 0) := by
    simp [v, Matrix.det_fin_three, hQ', component_formPath, component_normalPath, radius_formPath,
      radius_normalPath hq, hij, hij.symm]
  have h := relSign_mul_sign_det hD hv (u := ![]) (r := ![]) (fun l => l.elim0)
    (e₂.trans_ne (neg_ne_zero.2 p₂.ne')) hE hG
  rw [e₂, sign_neg (neg_lt_zero.2 p₂)] at h
  rcases hQ with ⟨hQ, rfl⟩ | ⟨hQ, rfl⟩
  · have e₁ : Matrix.det (.of fun l k => Q (v k) l) = y₁ σ * y₂ 0 * y₃ σ := by
      simp [v, Matrix.det_fin_three, hQ, component_formPath, component_normalPath, radius_formPath,
        radius_normalPath hq, hij, hij.symm, mul_comm]
    rw [e₁, sign_pos (mul_pos p₁ (r₃.pos σ))] at h
    simpa [neg_eq_iff_eq_neg] using h
  · have e₁ : Matrix.det (.of fun l k => Q (v k) l) = -(y₁ σ * y₂ 0 * y₃ 0) := by
      simp [v, Matrix.det_fin_three, hQ, component_formPath, component_normalPath, radius_formPath,
        radius_normalPath hq, hij, hij.symm, mul_comm, mul_left_comm]
    rw [e₁, sign_neg (neg_lt_zero.2 (mul_pos p₁ (r₃.pos 0)))] at h
    simpa using h

/-- The borders of two successive edges, compared with the border of the square. -/
private theorem relSign_edgeBorder (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (hχ : IsSlow χ) (hχ' : IsSlow fun t => χ (t - -τ)) (h0 : ∀ t, 0 ≤ χ t) (h1 : χ 0 ≠ 0)
    (hE : Frames ν β m q ((edgeBorder χ q j c b).append ((edgeBorder χ q i a c).transport
      (shift (-τ)) (shift τ)))) (hG : Frames ν β m q (squareBorder χ q i j a b)) :
    relSign (cubeOperator ν β m fun _ => q) (slowPaths (FlatTorus 3) 0) (slowPaths (FlatTorus 3) 0)
      (evalForms (FlatTorus 3)) ((edgeBorder χ q j c b).append
        ((edgeBorder χ q i a c).transport (shift (-τ)) (shift τ))) (squareBorder χ q i j a b) =
      if a < 0 ∧ c < 0 ∧ 0 < b then 1 else -1 := by
  have hτ' : 0 - τ < 0 := by simpa using hτ
  have h4 : χ ≠ 0 := fun h => h1 (congrFun h 0)
  have h0' (t : ℝ) := h0 (t - -τ)
  have h1' : χ (-τ - -τ) ≠ 0 := by rwa [sub_self]
  have h4' : (fun t => χ (t - -τ)) ≠ 0 := fun h => h1' (congrFun h (-τ))
  rcases ha.lt_or_gt with ha | ha <;> rcases hc.lt_or_gt with hc | hc <;>
    rcases hb.lt_or_gt with hb | hb <;>
    simp only [edgeBorder, squareBorder, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, and_true,
      and_false, if_true, if_false] at hE hG ⊢
  · exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := ![]) (ρ := ![]) (fun l => l.elim0)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG
  · exact relSign_three hq hs hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ r₃ hD ha hb
      (.inr ⟨fun v => ext_three rfl rfl rfl, rfl⟩) (fun v => ext_three rfl rfl rfl) hE hG
  · obtain ⟨z, hz, hz', hz0⟩ := r₃.exists_neg h0 hχ hτ' ha hb h1
    exact relSign_unknown hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD hz hE hG
      ((cubeOperator_normalPath hq hs hz.contDiff hz').trans (normalPath_eq_neg _))
      (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
      (.inl ⟨fun v => ext_three rfl rfl rfl, hz0⟩) (fun v => ext_two rfl rfl)
  · exact relSign_three hq hs hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ r₃ hD ha hb
      (.inl ⟨fun v => ext_three rfl rfl rfl, rfl⟩) (fun v => ext_three rfl rfl rfl) hE hG
  · obtain ⟨u, ρ, hu⟩ := exists_sub_unknown hq hs r₃ hD ha hb hχ hχ' h0 h4 h0' h4'
    exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := ![u]) (ρ := ![ρ])
      (fun (l : Fin 1) => by rw [Subsingleton.elim l 0]; exact hu)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG
  · obtain ⟨z, hz, hz', hz0⟩ := r₃.exists_pos h0' hχ' (neg_lt_zero.2 hτ) ha hb h1'
    exact relSign_unknown hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD hz hE hG
      ((cubeOperator_normalPath hq hs hz.contDiff hz').trans (normalPath_eq_neg _))
      (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
      (.inr ⟨fun v => ext_three rfl rfl rfl, hz0⟩) (fun v => ext_two rfl rfl)
  · obtain ⟨u, ρ, hu⟩ := exists_sub_unknown hq hs r₃ hD ha hb hχ hχ h0 h4 h0 h4
    exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := ![u]) (ρ := ![ρ])
      (fun (l : Fin 1) => by rw [Subsingleton.elim l 0]; exact hu)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG
  · exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := ![]) (ρ := ![]) (fun l => l.elim0)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG

/-- The order of the two components. -/
private theorem relSign_squareBorder (ha : a ≠ 0) (hb : b ≠ 0)
    (hE : Frames ν β m q (squareBorder χ q j i a b))
    (hG : Frames ν β m q (squareBorder χ q i j a b)) :
    relSign (cubeOperator ν β m fun _ => q) (slowPaths (FlatTorus 3) 0) (slowPaths (FlatTorus 3) 0)
      (evalForms (FlatTorus 3)) (squareBorder χ q j i a b)
      (squareBorder χ q i j a b) = -1 := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp only [squareBorder, ha, hb, ha.not_gt, hb.not_gt, and_true, and_false, if_true,
      if_false] at hE hG ⊢
  · exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := ![]) (ρ := ![]) (fun l => l.elim0)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG
  · exact relSign_three hq hs hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ r₃ hD ha hb
      (.inl ⟨fun v => ext_three rfl rfl rfl, rfl⟩) (fun v => ext_three rfl rfl rfl) hE hG
  · exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := 0) (ρ := 1)
      (fun l => ⟨zero_mem _, one_pos, hD.map_zero.trans (by simp)⟩)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG
  · exact relSign_two hq hij r₁ ha₁ hb₁ r₂ ha₂ hb₂ hD (u := ![]) (ρ := ![]) (fun l => l.elim0)
      (fun v => ext_two rfl rfl) (fun v => ext_two rfl rfl) hE hG

end Corner

/-- The equation of the component that changes its sign. -/
private theorem exists_hasRatesAt_four (τ : ℝ) :
    ∃ y, HasRatesAt (fun t => 4 * crossForm (t + τ)) y (-4) 4 := by
  obtain ⟨H, hH⟩ : ∃ H, HasRatesAt _ H _ _ := ⟨_, (hasRatesAt_crossForm 0 2).comp_add τ⟩
  refine ⟨H, ?_⟩
  convert hH using 1
  · exact funext fun t => by ring
  · norm_num
  · norm_num

/-- The sign `-1` of the edges between two unstable classes. -/
def edgeSign (a b : ℝ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

section Square

variable (ν β s) in
/-- The coefficient of the normal equation at a point of the square. -/
def squareRate (m : Fin 3 → ℝ) (k l : Fin 3) (x y : ℝ) : ℝ :=
  s + ν ⬝ᵥ Function.update (Function.update m l y) k x + β

variable {m : Fin 3 → ℝ} {k l : Fin 3} (hkl : k ≠ l)
include hkl

/-- The coefficient along a path on which the two components change their signs. -/
private theorem exists_hasRatesAt_square (x y : ℝ) : ∃ h, HasRatesAt
    (fun t => squareRate ν β s m k l (crossForm (t + x)) (crossForm (t + y))) h
      (squareRate ν β s m k l (-1) (-1)) (squareRate ν β s m k l 1 1) := by
  have h (x y : ℝ) : squareRate ν β s m k l x y =
      (squareRate ν β s m k l 0 0 + ν k * x) + ν l * y := by
    have h1 : Function.update (Function.update m l y) k x =
        Function.update (Function.update m l 0) k 0 + Pi.single k x + Pi.single l y := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [hkl]
      · by_cases hj' : j = l
        · subst hj'
          simp [hj]
        · simp [hj, hj']
    rw [squareRate, h1, dotProduct_add, dotProduct_add, dotProduct_single, dotProduct_single,
      squareRate]
    ring
  obtain ⟨H, hH⟩ : ∃ H, HasRatesAt _ H _ _ :=
    ⟨_, ((hasRatesAt_crossForm (squareRate ν β s m k l 0 0) (ν k / 2)).comp_add x).add
      ((hasRatesAt_crossForm 0 (ν l / 2)).comp_add y)⟩
  refine ⟨H, ?_⟩
  rw [h (-1), h 1, funext fun t => h (crossForm (t + x)) (crossForm (t + y))]
  convert hH using 1
  · exact funext fun t => by ring
  · ring
  · ring

variable {χ : ℝ → ℝ} (hm : ∀ j, m j ^ 2 = 1) (hq : ‖q‖ = 1) (hs : unitI * q * unitI = s • q)
  (h0 : ∀ t, 0 ≤ χ t)
include hm hq hs h0

/-- One border for all pairs of times. -/
private theorem frames_squareBorder (hχ : IsSlow χ) (h1 : χ ≠ 0) {a b : ℝ}
    (ea : squareRate ν β s m k l (-1) (-1) = a) (eb : squareRate ν β s m k l 1 1 = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ) :
    Frames ν β (fun t => Function.update (Function.update m l (crossForm (t + y))) k
      (crossForm (t + x))) q (squareBorder χ q k l a b) := by
  obtain ⟨n, F⟩ := exists_isMovingFrame hq hs
  obtain ⟨h, hr⟩ := exists_hasRatesAt_square (ν := ν) (m := m) (β := β) (s := s) hkl x y
  rw [ea, eb] at hr
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hq ▸ one_ne_zero)) hs
  have hc (τ : ℝ) : IsSolved (fun t => 4 * crossForm (t + τ)) ![] True := by
    obtain ⟨h, hr⟩ := exists_hasRatesAt_four τ
    exact hr.isSolved_initial (by norm_num) (by norm_num) trivial
  have h2 (j : Fin 3) : IsSolved (fun t => 4 * Function.update (Function.update m l
      (crossForm (t + y))) k (crossForm (t + x)) j) ![] (j = k ∨ j = l) := by
    by_cases hj : j = k
    · subst hj
      simpa using hc x
    by_cases hj' : j = l
    · subst hj'
      simpa [hj] using hc y
    · have h1 := (hasRatesAt_crossForm (4 * m j) 0).isSolved (E := False) (by
        have := hm j
        nlinarith) id
      simpa [hj, hj'] using h1
  have h3 : IsSolved (fun _ => -2 * s) ![] False := by
    have h1 := (hasRatesAt_crossForm (-2 * s) 0).isSolved (E := False) (by nlinarith) id
    simpa using h1
  have hw (y : Fin 2 → ℝ) : ∃ b : (Fin 3 → ℝ) × ℍ[ℝ], ∀ c : (Fin 3 → ℝ) × ℍ[ℝ],
      ((∀ j, j = k ∨ j = l → c.1 j = b.1 j) ∧ (False → ⟪n, c.2⟫ = ⟪n, b.2⟫ ∧
        ⟪n * unitI, c.2⟫ = ⟪n * unitI, b.2⟫) ∧ (False → ⟪q, c.2⟫ = ⟪q, b.2⟫)) ↔
      ∀ i, (![(Pi.single k 1, 0), (Pi.single l 1, 0)] i : (Fin 3 → ℝ) × ℍ[ℝ]).1 ⬝ᵥ c.1 +
        ⟪(![(Pi.single k 1, 0), (Pi.single l 1, 0)] i : (Fin 3 → ℝ) × ℍ[ℝ]).2, c.2⟫ = y i :=
    ⟨(fun j => if j = k then y 0 else y 1, 0), fun c => by simp [Fin.forall_fin_two, hkl.symm]⟩
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp only [squareBorder, ha, hb, ha.not_gt, hb.not_gt, and_true, and_false, if_true, if_false]
  · exact F.isFraming (.const q) h2 h3 (hr.isSolved (mul_pos_of_neg_of_neg ha hb) id)
      (fun j => j.elim0) hw
  · refine F.isFraming (.const q) h2 h3 (hr.isSolved_initial ha hb trivial) (fun j => j.elim0)
      fun y => ⟨(fun j => if j = k then y 0 else y 1, -y 2 • q), fun c => ?_⟩
    simp [Fin.forall_fin_succ, real_inner_smul_right, hq, neg_eq_iff_eq_neg, and_assoc, hkl.symm]
  · exact F.isFraming (.const q) h2 h3 (hr.isSolved_unknown ha hb id hχ h0 h1)
      (fun (j : Fin 1) => Subsingleton.elim 0 j ▸ hχ) hw
  · exact F.isFraming (.const q) h2 h3 (hr.isSolved (mul_pos ha hb) id) (fun j => j.elim0) hw

variable (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ) (h1 : χ 0 ≠ 0) {a b c c' : ℝ}
  (ea : squareRate ν β s m k l (-1) (-1) = a) (eb : squareRate ν β s m k l 1 1 = b)
  (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
include hχ hχ' h1 ea eb ha hb hc hc'

/-- **The product of the signs of the four edges**, from the sign of the transport. -/
theorem mul_signs_edgeBorder {T : ℝ} (hT : 0 < T) {S : ℤ} (hS0 : S ≠ 0)
    (h : TransportSign (fun x => squareOperator ν β (fun b => Function.update m l (crossTime b)) k
      (fun _ => q) (2 * T * (1 - x) : ℝ) (2 * T * x : ℝ)) (slowPaths (FlatTorus 3) 0)
      (slowPaths (FlatTorus 3) 0) (evalForms (FlatTorus 3))
      ((edgeBorder χ q l c b).append ((edgeBorder χ q k a c).transport (shift (-(2 * T)))
        (shift (2 * T))))
      (((edgeBorder χ q l a c').transport (shift (-(2 * T))) (shift (2 * T))).append
        (edgeBorder χ q k c' b))
      ((-1) ^ ((edgeBorder χ q l c b).m * ((edgeBorder χ q k a c).m + (edgeBorder χ q k a c).n) +
        (edgeBorder χ q l a c').n * ((edgeBorder χ q k c' b).m + (edgeBorder χ q k c' b).n)) * S)) :
    S = -(edgeSign a c * edgeSign c b * (edgeSign a c' * edgeSign c' b)) := by
  have h2 : χ ≠ 0 := fun h => h1 (congrFun h 0)
  have hχs := isSlow_of_hasCompactSupport hχ hχ'
  have hS (τ : ℝ) : IsSlow fun t => χ (t - τ) :=
    isSlow_of_hasCompactSupport (hχ.comp (contDiff_id.sub contDiff_const))
      (hχ'.comp_homeomorph (Homeomorph.subRight τ))
  have hG := frames_squareBorder hkl hm hq hs h0 hχs h2 ea eb ha hb
  have hG' (x y : ℝ) : Frames ν β (fun t => Function.update (Function.update m l
      (crossForm (t + y))) k (crossForm (t + x))) q (squareBorder χ q l k a b) := by
    have e (x y : ℝ) : squareRate ν β s m l k y x = squareRate ν β s m k l x y := by
      rw [squareRate, Function.update_comm hkl, ← squareRate]
    convert frames_squareBorder (ν := ν) (β := β) hkl.symm hm hq hs h0 hχs h2 ((e _ _).trans ea)
      ((e _ _).trans eb) ha hb y x using 2
    exact Function.update_comm hkl.symm _ _ _
  -- the scalar equations
  choose y hy using exists_hasRatesAt_four
  have hk (a b : ℝ) : HasRatesAt (fun t => 4 * Function.update (Function.update m l
      (crossForm (t + b))) k (crossForm (t + a)) k) (y a) (-4) 4 := by
    simpa using hy a
  have hl (a b : ℝ) : HasRatesAt (fun t => 4 * Function.update (Function.update m l
      (crossForm (t + b))) k (crossForm (t + a)) l) (y b) (-4) 4 := by
    simpa [hkl.symm] using hy b
  choose z hz using exists_hasRatesAt_square (ν := ν) (m := m) (β := β) (s := s) hkl
  rw [ea, eb] at hz
  have h4 : (-4 : ℝ) < 0 := by norm_num
  have h4' : (0 : ℝ) < 4 := by norm_num
  have hT' : 0 < 2 * T := by positivity
  -- the signs
  obtain ⟨hE, hF⟩ := h.isFraming (mul_ne_zero (by simp) hS0)
  have hD (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    (h.1 x hx).isLinearMap (U0 := slowPaths (FlatTorus 3) 0)
  have hD0 := hD 0 ⟨le_rfl, zero_le_one⟩
  have hD1 := hD 1 ⟨zero_le_one, le_rfl⟩
  have h3 := FarFloer.Taubes.transportSign_eq_mul (G := squareBorder χ q k l a b) hD h
    (mul_ne_zero (by simp) hS0) (by have := hE.index_eq hD0 (hG _ _); omega) (fun x _ => hG _ _)
  obtain ⟨hF₁, hF₂⟩ := relSign_append_comm hD1 hF
  have h5 := relSign_edgeBorder hq hs hkl (hk _ _) h4 h4' (hl _ _) h4 h4' (hz _ _) hD0 ha hb hc
    hT' hχs (hS _) h0 h1 hE (hG _ _)
  have h6 := relSign_edgeBorder hq hs hkl.symm (hl _ _) h4 h4' (hk _ _) h4 h4' (hz _ _) hD1 ha hb
    hc' hT' hχs (hS _) h0 h1 hF₁ (hG' _ _)
  have h7 := relSign_squareBorder hq hs hkl (hk _ _) h4 h4' (hl _ _) h4 h4' (hz _ _) hD1 ha hb
    (hG' _ _) (hG _ _)
  have h8 := h3.trans (congrArg₂ (· * ·) h5 ((relSign_trans hD1 (hG _ _) hF₁ hF).symm.trans
    (congrArg₂ (· * ·) ((relSign_comm hD1).trans ((relSign_trans hD1 hF₁ (hG' _ _)
      (hG _ _)).symm.trans (congrArg₂ (· * ·) h6 h7))) hF₂)))
  clear h3 h5 h6 h7 hF₂ hE hF hF₁ hG hG' h
  rcases ha.lt_or_gt with ha | ha <;> rcases hc.lt_or_gt with hc | hc <;>
    rcases hb.lt_or_gt with hb | hb <;> rcases hc'.lt_or_gt with hc' | hc' <;>
    simp only [edgeBorder, edgeSign, ha, hb, hc, hc', ha.not_gt, hb.not_gt, hc.not_gt, hc'.not_gt,
      and_true, and_false, if_true, if_false] at h8 ⊢ <;>
    simp [cubeBorder, Border.m, Border.n, Border.transport] at h8 ⊢ <;> omega

attribute [local instance] SliceDatum.normedSections SliceDatum.innerSections

/-- **The product of the signs of the four edges of a square** of the cube is `-1`, apart from the
signs `-1` of the edges between unstable classes. -/
theorem eventually_mul_signs_edgeBorder
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
    {hT : SolvableOperator (freeOperator hn)}
    {K N : EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    {k' : EReal → EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    {B : C(EReal × EReal, Completion (FrameFields datum.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields datum.isLocalFrameOn SpinorPair))}
    (h₀ : ∀ x : ℝ, HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
      (fun b => cubePoint (Function.update (Function.update m l (crossTime b)) k x) 0 q) hn 0
        fun b => K b + ((x + 1) / 2) • (N b - K b))
    (h : IsSquareTerm hT (fun a b => K b + ((crossTime a + 1) / 2) • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields datum.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {L : 𝓛 → Completion (SmoothSection datum.pairs) →L[ℝ]
        Completion (SmoothSection datum.pairs)}
      {σ : 𝓛 → 𝓛 → BorderFunction datum.pairs.cylinder.jets
        (Lp SlicePair 2 datum.metric.cylinder.volume)},
      datum.AreSigns L σ → ∀ {x x' y y' : 𝓛}, L x = datum.sliceTerms B δ (⊤, ⊥) →
      L x' = datum.sliceTerms B δ (⊥, ⊥) → L y = datum.sliceTerms B δ (⊤, ⊤) →
      L y' = datum.sliceTerms B δ (⊥, ⊤) → ∀ {sb sc sf sg : ℤ},
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊤ 0) (σ y x) (edgeBorder χ q l c b) sb →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊥ 0) (σ y' x') (edgeBorder χ q l a c')
          sc →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊥) (σ x x') (edgeBorder χ q k a c) sf →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊤) (σ y y') (edgeBorder χ q k c' b)
          sg →
        sb * sf * (sc * sg) = -(edgeSign a c * edgeSign c b * (edgeSign a c' * edgeSign c' b)) := by
  filter_upwards [eventually_transportSign_squareOperator h₀ h h' hgap] with δ h2 hδ 𝓛 L σ hσ x x'
    y y' hx hx' hy hy' sb sc sf sg gb gc gf gg
  obtain ⟨h3, h4⟩ := h2 hδ hσ hx hx' hy hy' gb gc gf gg
  obtain ⟨T, h5, hT⟩ := (h4.and (eventually_gt_atTop 0)).exists
  exact mul_signs_edgeBorder hkl hm hq hs h0 hχ hχ' h1 ea eb ha hb hc hc' hT h3 h5

end Square

end FurtherTheory.TorusCube
