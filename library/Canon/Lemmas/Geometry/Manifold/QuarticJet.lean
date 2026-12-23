import Canon.Lemmas.Geometry.Manifold.NormalFormJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Jets of maps that are quartic on the lines through the origin

A smooth map `G` between normed spaces is a *line quartic* if
`G (t v) = t L v + t² A₂ v + t³ A₃ v + t⁴ A₄ v` for all `v` and `t`; every polynomial map of
degree at most four vanishing at the origin is one.  Its derivatives at the origin are read off
the coefficients: the differential is `L`, the second derivative is the polar form of `2 A₂`, and
the third and fourth derivatives on the diagonal are `6 A₃` and `24 A₄`.

The file also holds the formula for the intrinsic third derivative of a `3`-jet with any choice
of the preimage that enters it, and criteria for the strata `S₁,₁` of `2`-jets.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The `n`-th derivative at the origin, on the diagonal `(v, …, v)`, is the `n`-th derivative of
the restriction to the line through `v`. -/
theorem iteratedFDeriv_zero_diag {f : E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (v : E) :
    iteratedFDeriv ℝ n f 0 (fun _ => v) = iteratedDeriv n (fun t : ℝ => f (t • v)) 0 := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ v).iteratedFDeriv_comp_right hf 0 (i := n)
    (by exact_mod_cast le_top)
  have h' : (fun t : ℝ => f (t • v)) = f ∘ ContinuousLinearMap.toSpanSingleton ℝ v := by
    ext t
    simp
  rw [iteratedDeriv_eq_iteratedFDeriv, h', h]
  simp

/-- The derivatives at the origin of a polynomial curve of degree at most four through the
origin. -/
theorem iteratedDeriv_quartic_zero (a₁ a₂ a₃ a₄ : F) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃ + t ^ 4 • a₄) 0 =
      if n = 1 then a₁ else if n = 2 then (2 : ℝ) • a₂ else if n = 3 then (6 : ℝ) • a₃
        else if n = 4 then (24 : ℝ) • a₄ else 0 := by
  have h1 : ContDiffAt ℝ n (fun t : ℝ => t • a₁) 0 := by fun_prop
  have h2 : ContDiffAt ℝ n (fun t : ℝ => t ^ 2 • a₂) 0 := by fun_prop
  have h3 : ContDiffAt ℝ n (fun t : ℝ => t ^ 3 • a₃) 0 := by fun_prop
  have h4 : ContDiffAt ℝ n (fun t : ℝ => t ^ 4 • a₄) 0 := by fun_prop
  rw [iteratedDeriv_fun_add ((h1.add h2).add h3) h4, iteratedDeriv_fun_add (h1.add h2) h3,
    iteratedDeriv_fun_add h1 h2, iteratedDeriv_smul_const (by fun_prop),
    iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_smul_const (by fun_prop),
    iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_fun_id_zero,
    iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
  by_cases h1 : n = 1
  · subst h1
    simp
  by_cases h2 : n = 2
  · subst h2
    simp
  by_cases h3 : n = 3
  · subst h3
    simp [Nat.factorial]
  by_cases h4 : n = 4
  · subst h4
    simp [Nat.factorial]
  simp [h1, h2, h3, h4]

/-- The second derivative of a smooth map is symmetric. -/
theorem iteratedFDeriv_two_swap {f : E → F} (hf : ContDiff ℝ ∞ f) (x u v : E) :
    iteratedFDeriv ℝ 2 f x ![u, v] = iteratedFDeriv ℝ 2 f x ![v, u] := by
  have h : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
  simp only [iteratedFDeriv_two_apply]
  exact h u v

/-- Polarisation: the second derivative of a smooth map from its values on the diagonal. -/
theorem two_smul_iteratedFDeriv_two {f : E → F} (hf : ContDiff ℝ ∞ f) (x u v : E) :
    (2 : ℝ) • iteratedFDeriv ℝ 2 f x ![u, v] =
      iteratedFDeriv ℝ 2 f x ![u + v, u + v] - iteratedFDeriv ℝ 2 f x ![u, u] -
        iteratedFDeriv ℝ 2 f x ![v, v] := by
  have h := iteratedFDeriv_two_swap hf x u v
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  simp only [map_add, add_apply]
  rw [← h, two_smul]
  abel

/-- `G` is smooth and restricts, on each line through the origin, to a polynomial curve of
degree at most four: `G (t v) = t L v + t² A₂ v + t³ A₃ v + t⁴ A₄ v`. -/
def IsLineQuartic (G : E → F) (L : E →L[ℝ] F) (A₂ A₃ A₄ : E → F) : Prop :=
  ContDiff ℝ ∞ G ∧
    ∀ (v : E) (t : ℝ), G (t • v) = t • L v + t ^ 2 • A₂ v + t ^ 3 • A₃ v + t ^ 4 • A₄ v

namespace IsLineQuartic

variable {G : E → F} {L : E →L[ℝ] F} {A₂ A₃ A₄ : E → F}

/-- A line quartic is smooth. -/
theorem contDiff (hG : IsLineQuartic G L A₂ A₃ A₄) : ContDiff ℝ ∞ G := hG.1

/-- The derivatives at the origin of a line quartic, on the diagonal. -/
theorem iteratedFDeriv_diag (hG : IsLineQuartic G L A₂ A₃ A₄) (n : ℕ) (v : E) :
    iteratedFDeriv ℝ n G 0 (fun _ => v) =
      if n = 1 then L v else if n = 2 then (2 : ℝ) • A₂ v else if n = 3 then (6 : ℝ) • A₃ v
        else if n = 4 then (24 : ℝ) • A₄ v else 0 := by
  rw [iteratedFDeriv_zero_diag hG.1, ← iteratedDeriv_quartic_zero]
  exact congrArg (fun g => iteratedDeriv n g 0) (funext fun t => hG.2 v t)

/-- The derivative at the origin of a line quartic is its linear coefficient. -/
theorem fderiv_zero (hG : IsLineQuartic G L A₂ A₃ A₄) : fderiv ℝ G 0 = L := by
  ext v
  have h1 := hG.iteratedFDeriv_diag 1 v
  rw [iteratedFDeriv_one_apply] at h1
  simpa using h1

/-- The second derivative at the origin of a line quartic, on the diagonal. -/
theorem iteratedFDeriv_two_self (hG : IsLineQuartic G L A₂ A₃ A₄) (v : E) :
    iteratedFDeriv ℝ 2 G 0 ![v, v] = (2 : ℝ) • A₂ v := by
  have h2 := hG.iteratedFDeriv_diag 2 v
  rw [if_neg (by norm_num), if_pos rfl] at h2
  rw [← h2]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The second derivative at the origin of a line quartic is the polar form of `2 A₂`. -/
theorem iteratedFDeriv_two (hG : IsLineQuartic G L A₂ A₃ A₄) (u v : E) :
    iteratedFDeriv ℝ 2 G 0 ![u, v] = A₂ (u + v) - A₂ u - A₂ v := by
  have hp := two_smul_iteratedFDeriv_two hG.1 0 u v
  rw [hG.iteratedFDeriv_two_self, hG.iteratedFDeriv_two_self, hG.iteratedFDeriv_two_self,
    ← smul_sub, ← smul_sub] at hp
  exact smul_right_injective F (two_ne_zero (α := ℝ)) hp

/-- The third derivative at the origin of a line quartic, on the diagonal. -/
theorem iteratedFDeriv_three (hG : IsLineQuartic G L A₂ A₃ A₄) (v : E) :
    iteratedFDeriv ℝ 3 G 0 ![v, v, v] = (6 : ℝ) • A₃ v := by
  have h3 := hG.iteratedFDeriv_diag 3 v
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at h3
  rw [← h3]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The fourth derivative at the origin of a line quartic, on the diagonal. -/
theorem iteratedFDeriv_four (hG : IsLineQuartic G L A₂ A₃ A₄) (v : E) :
    iteratedFDeriv ℝ 4 G 0 ![v, v, v, v] = (24 : ℝ) • A₄ v := by
  have h4 := hG.iteratedFDeriv_diag 4 v
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at h4
  rw [← h4]
  congr 1
  ext i
  fin_cases i <;> rfl

end IsLineQuartic

variable {G : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} {L : E →L[ℝ] F} {A₂ A₃ A₄ : E → F}

/-- The differential at the origin of the jet of a line quartic is its linear coefficient. -/
theorem IsLineQuartic.differential_jet (hG : IsLineQuartic G L A₂ A₃ A₄) {k : ℕ} (hk : 1 ≤ k) :
    JetSpace.differential hk (jet 𝓘(ℝ, E) 𝓘(ℝ, F) k G 0) = L := by
  rw [differential_jet_vec, hG.fderiv_zero]

/-- The second derivative at the origin of the jet of a line quartic is the polar form of
`2 A₂`. -/
theorem IsLineQuartic.iteratedDerivative_two_jet (hG : IsLineQuartic G L A₂ A₃ A₄) {k : ℕ}
    (hk : 2 ≤ k) (u v : E) :
    JetSpace.iteratedDerivative 2 hk (jet 𝓘(ℝ, E) 𝓘(ℝ, F) k G 0) ![u, v] =
      A₂ (u + v) - A₂ u - A₂ v := by
  rw [iteratedDerivative_jet_vec, hG.iteratedFDeriv_two]

/-- The second derivative at the origin of the jet of a line quartic, on the diagonal. -/
theorem IsLineQuartic.iteratedDerivative_two_jet_self (hG : IsLineQuartic G L A₂ A₃ A₄) {k : ℕ}
    (hk : 2 ≤ k) (v : E) :
    JetSpace.iteratedDerivative 2 hk (jet 𝓘(ℝ, E) 𝓘(ℝ, F) k G 0) ![v, v] = (2 : ℝ) • A₂ v := by
  rw [iteratedDerivative_jet_vec, hG.iteratedFDeriv_two_self]

/-- The third derivative at the origin of the jet of a line quartic, on the diagonal. -/
theorem IsLineQuartic.iteratedDerivative_three_jet (hG : IsLineQuartic G L A₂ A₃ A₄) {k : ℕ}
    (hk : 3 ≤ k) (v : E) :
    JetSpace.iteratedDerivative 3 hk (jet 𝓘(ℝ, E) 𝓘(ℝ, F) k G 0) ![v, v, v] = (6 : ℝ) • A₃ v := by
  rw [iteratedDerivative_jet_vec, hG.iteratedFDeriv_three]

/-- The fourth derivative at the origin of the jet of a line quartic, on the diagonal. -/
theorem IsLineQuartic.iteratedDerivative_four_jet (hG : IsLineQuartic G L A₂ A₃ A₄) {k : ℕ}
    (hk : 4 ≤ k) (v : E) :
    JetSpace.iteratedDerivative 4 hk (jet 𝓘(ℝ, E) 𝓘(ℝ, F) k G 0) ![v, v, v, v] =
      (24 : ℝ) • A₄ v := by
  rw [iteratedDerivative_jet_vec, hG.iteratedFDeriv_four]

end Calculus

section Multilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A bilinear map is additive in its second argument. -/
theorem map_vec_two_add_right (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F)
    (a b c : E) : D ![a, b + c] = D ![a, b] + D ![a, c] :=
  (D.curryLeft a).cons_add ![] b c

/-- A bilinear map is homogeneous in its second argument. -/
theorem map_vec_two_smul_right (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F)
    (a b : E) (t : ℝ) : D ![a, t • b] = t • D ![a, b] :=
  (D.curryLeft a).cons_smul ![] t b

/-- A bilinear map is additive in its first argument. -/
theorem map_vec_two_add_left (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F)
    (a b c : E) : D ![a + b, c] = D ![a, c] + D ![b, c] :=
  D.cons_add ![c] a b

/-- A bilinear map is homogeneous in its first argument. -/
theorem map_vec_two_smul_left (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F)
    (a c : E) (t : ℝ) : D ![t • a, c] = t • D ![a, c] :=
  D.cons_smul ![c] t a

/-- A trilinear map is additive in its last argument. -/
theorem map_vec_three_add_last (D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) F)
    (a b c c' : E) : D ![a, b, c + c'] = D ![a, b, c] + D ![a, b, c'] :=
  ((D.curryLeft a).curryLeft b).cons_add ![] c c'

/-- A trilinear map is homogeneous in its last argument. -/
theorem map_vec_three_smul_last (D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) F)
    (a b c : E) (t : ℝ) : D ![a, b, t • c] = t • D ![a, b, c] :=
  ((D.curryLeft a).curryLeft b).cons_smul ![] t c

/-- A trilinear map on `(t v, t v, s w)`. -/
theorem map_vec_three_smul (D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) F) (t s : ℝ)
    (v w : E) : D ![t • v, t • v, s • w] = (t ^ 2 * s) • D ![v, v, w] := by
  have h : (![t • v, t • v, s • w] : Fin 3 → E) = fun i => ![t, t, s] i • ![v, v, w] i := by
    funext i
    fin_cases i <;> rfl
  rw [h, D.map_smul_univ, Fin.prod_univ_three]
  congr 1
  simp [pow_two]

/-- A quadrilinear map is homogeneous of degree four on the diagonal. -/
theorem map_vec_four_smul (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) F) (t : ℝ)
    (v : E) : D ![t • v, t • v, t • v, t • v] = t ^ 4 • D ![v, v, v, v] := by
  have h : (![t • v, t • v, t • v, t • v] : Fin 4 → E) =
      fun i => (fun _ : Fin 4 => t) i • ![v, v, v, v] i := by
    funext i
    fin_cases i <;> rfl
  rw [h, D.map_smul_univ]
  simp

end Multilinear

section Jets

open JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The derivatives of a truncated jet are those of the jet. -/
theorem iteratedDerivative_truncate {k l : ℕ} (n : ℕ) (hn : n ≤ l) (h : l ≤ k)
    (σ : JetSpace I I' M N k) :
    iteratedDerivative n hn (truncate h σ) = iteratedDerivative n (hn.trans h) σ :=
  Quotient.inductionOn σ fun _ => rfl

/-- The kernel of the intrinsic second derivative of a jet, as a set of vectors of the model:
the `v` in the kernel of the differential such that `D²σ(v, u)` lies in the image of the
differential for every `u` in that kernel. -/
theorem mem_map_ker_intrinsicSecondDerivative {k : ℕ} (hk : 2 ≤ k) (σ : JetSpace I I' M N k)
    (v : E) :
    v ∈ (LinearMap.ker (intrinsicSecondDerivative hk σ)).map
        (kernel (one_le_two.trans hk) σ).subtype ↔
      differential (one_le_two.trans hk) σ v = 0 ∧
        ∀ u, differential (one_le_two.trans hk) σ u = 0 →
          iteratedDerivative 2 hk σ ![v, u] ∈
            LinearMap.range (differential (one_le_two.trans hk) σ : E →ₗ[ℝ] E') := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun u hu => ?_⟩
    have h1 := LinearMap.congr_fun (LinearMap.mem_ker.1 hy) ⟨u, hu⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 h1
  · rintro ⟨hv, h⟩
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext u
    exact (Submodule.Quotient.mk_eq_zero _).2 (h u u.2)

/-- **The intrinsic third derivative does not depend on the choice it makes.**  For a `3`-jet
`σ` and a vector `v` such that `D²σ(v, u)` lies in the image of the differential for every `u`
in its kernel, the intrinsic third derivative at `v` is the class of
`D³σ(v, v, v) - 3 D²σ(v, w)` for every `w` with `dσ w = D²σ(v, v)`. -/
theorem intrinsicThirdDerivative_eq {σ : JetSpace I I' M N 3} {v w : E}
    (hvu : ∀ u, differential (by decide) σ u = 0 → iteratedDerivative 2 (by decide) σ ![v, u] ∈
      LinearMap.range (differential (by decide) σ : E →ₗ[ℝ] E'))
    (hw : differential (by decide) σ w = iteratedDerivative 2 (by decide) σ ![v, v]) :
    intrinsicThirdDerivative σ v = Submodule.mkQ _ (iteratedDerivative 3 le_rfl σ ![v, v, v] -
      (3 : ℝ) • iteratedDerivative 2 (by decide) σ ![v, w]) := by
  have hw₀ := Classical.epsilon_spec (p := fun w => differential (by decide) σ w =
    iteratedDerivative 2 (by decide) σ ![v, v]) ⟨w, hw⟩
  set w₀ := Classical.epsilon fun w => differential (by decide) σ w =
    iteratedDerivative 2 (by decide) σ ![v, v] with hw₀_def
  have hk : differential (by decide) σ (w₀ - w) = 0 := by rw [map_sub, hw₀, hw, sub_self]
  have h1 := hvu _ hk
  rw [sub_eq_add_neg, map_vec_two_add_right, ← neg_one_smul ℝ w, map_vec_two_smul_right] at h1
  unfold intrinsicThirdDerivative
  rw [← hw₀_def, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h2 := Submodule.smul_mem _ (-3 : ℝ) h1
  convert h2 using 1
  simp only [smul_add, smul_smul]
  module

variable [FiniteDimensional ℝ E]

/-- **The stratum `S₁,₁`.**  A `2`-jet of corank one on a three-dimensional source, whose second
derivative on the kernel of the differential takes its values in the image of the differential,
lies in `S₁,₁`. -/
theorem mem_boardmanStratum_one_one {H'' : Type*} [TopologicalSpace H'']
    {J : ModelWithCorners ℝ (Fin 3 → ℝ) H''} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
    (hE : Module.finrank ℝ E = 3) {σ : JetSpace I J M N' 2}
    (h1 : truncate one_le_two σ ∈ thomBoardmanStratum 1)
    (hvu : ∀ v u, differential one_le_two σ v = 0 → differential one_le_two σ u = 0 →
      iteratedDerivative 2 le_rfl σ ![v, u] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ boardmanStratum 1 1 := by
  obtain ⟨hK, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE h1
  refine ⟨h1, ?_⟩
  have h0 : intrinsicSecondDerivative le_rfl σ = 0 := by
    ext v u
    exact (Submodule.Quotient.mk_eq_zero _).2 (hvu v u v.2 u.2)
  rw [h0, zero_mem_corankLocus_iff, Module.finrank_linearMap, hK, hL]
  rfl

/-- The cokernel of the differential of a jet of corank one into `ℝ³`, on a three-dimensional
source, is a line. -/
theorem finrank_cokernel_of_mem_thomBoardmanStratum_one {H'' : Type*} [TopologicalSpace H'']
    {J : ModelWithCorners ℝ (Fin 3 → ℝ) H''} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
    (hE : Module.finrank ℝ E = 3) {k : ℕ} (hk : 1 ≤ k) {σ : JetSpace I J M N' k}
    (h : truncate hk σ ∈ thomBoardmanStratum 1) :
    Module.finrank ℝ (Cokernel hk σ) = 1 := by
  have h' : Module.finrank ℝ (LinearMap.range (differential hk σ :
      E →ₗ[ℝ] (Fin 3 → ℝ))) + 1 = min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 3 → ℝ)) := by
    rw [← differential_truncate le_rfl hk σ]
    exact h
  rw [hE, Module.finrank_fin_fun, min_self] at h'
  have hq := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (differential hk σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
  rw [Module.finrank_fin_fun] at hq
  change Module.finrank ℝ ((Fin 3 → ℝ) ⧸
    LinearMap.range (differential hk σ : E →ₗ[ℝ] (Fin 3 → ℝ))) = 1
  omega

end Jets

section QuarticJets

open JetSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} {L : E →L[ℝ] F} {A₂ A₃ A₄ : E → F}

/-- The intrinsic third derivative at the origin of the jet of a line quartic, at a vector `v`
such that the polar form of `A₂` at `v` and any `u` of the kernel of `L` lies in the image of
`L`: the class of `6 A₃ v - 3 (A₂ (v + w) - A₂ v - A₂ w)` for every `w` with `L w = 2 A₂ v`. -/
theorem IsLineQuartic.intrinsicThirdDerivative_jet (hG : IsLineQuartic G L A₂ A₃ A₄) {v w : E}
    (hvu : ∀ u, L u = 0 → A₂ (v + u) - A₂ v - A₂ u ∈ LinearMap.range (L : E →ₗ[ℝ] F))
    (hw : L w = (2 : ℝ) • A₂ v) :
    intrinsicThirdDerivative (jet 𝓘(ℝ, E) 𝓘(ℝ, F) 3 G 0) v =
      Submodule.mkQ _ ((6 : ℝ) • A₃ v - (3 : ℝ) • (A₂ (v + w) - A₂ v - A₂ w)) := by
  rw [intrinsicThirdDerivative_eq (w := w), hG.iteratedDerivative_three_jet,
    hG.iteratedDerivative_two_jet]
  · intro u hu
    rw [hG.differential_jet] at hu ⊢
    rw [hG.iteratedDerivative_two_jet]
    exact hvu u hu
  · rw [hG.differential_jet, hw, hG.iteratedDerivative_two_jet_self]

end QuarticJets

section CoordinateQuarticJets

open JetSpace

variable {G : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯} {s : Finset (Fin 3)}
  {A₂ A₃ A₄ : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The `2`-jet at the origin of a line quartic of `ℝ³` whose linear coefficient is the
projection onto two coordinates lies in `S₁,₁` if the polar form of `A₂` on the kernel of the
projection takes its values in the image of the projection. -/
theorem IsLineQuartic.jet_two_mem_boardmanStratum_one_one
    (hG : IsLineQuartic G (coordProj s) A₂ A₃ A₄) (hs : s.card = 2)
    (hA : ∀ v u : Fin 3 → ℝ, (∀ i ∈ s, v i = 0) → (∀ i ∈ s, u i = 0) →
      ∀ i, i ∉ s → (A₂ (v + u) - A₂ v - A₂ u) i = 0) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2 G 0 ∈ boardmanStratum 1 1 := by
  refine mem_boardmanStratum_one_one (Module.finrank_fin_fun ℝ) ?_ fun v u hv hu => ?_
  · rw [truncate_jet]
    exact (mem_thomBoardmanStratum_iff_of_differential (hG.differential_jet le_rfl) 1).2
      (by rw [hs])
  · rw [hG.differential_jet, coordProj_eq_zero_iff] at hv hu
    rw [hG.differential_jet, hG.iteratedDerivative_two_jet, mem_range_coordProj]
    exact hA v u hv hu

/-- The intrinsic third derivative at the origin of the jet of a line quartic of `ℝ³` whose
linear coefficient is a coordinate projection vanishes at `v` exactly when
`6 A₃ v - 3 (A₂ (v + w) - A₂ v - A₂ w)` lies in the image of the projection, for any `w` which
the projection takes to `2 A₂ v`. -/
theorem IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
    (hG : IsLineQuartic G (coordProj s) A₂ A₃ A₄) {v w : Fin 3 → ℝ}
    (hvu : ∀ u : Fin 3 → ℝ, (∀ i ∈ s, u i = 0) → ∀ i, i ∉ s → (A₂ (v + u) - A₂ v - A₂ u) i = 0)
    (hw : coordProj s w = (2 : ℝ) • A₂ v) :
    intrinsicThirdDerivative (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3 G 0) v = 0 ↔
      ∀ i, i ∉ s → ((6 : ℝ) • A₃ v - (3 : ℝ) • (A₂ (v + w) - A₂ v - A₂ w)) i = 0 := by
  rw [hG.intrinsicThirdDerivative_jet (w := w) (fun u hu => (mem_range_coordProj s _).2
    (hvu u ((coordProj_eq_zero_iff s u).1 hu))) hw, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, hG.differential_jet, mem_range_coordProj]

end CoordinateQuarticJets

end Manifold
