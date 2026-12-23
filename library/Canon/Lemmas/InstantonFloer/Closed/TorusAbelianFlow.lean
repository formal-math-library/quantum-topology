/-
The small spectrum of the extended Hessian at the constant abelian connections of the torus.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Analysis.TorusFourierDeriv
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.SeibergWitten.TorusLinearization

/-!
# The spectral flow along constant abelian connections of the flat torus

At the connection `(c i, 0, 0)` of the flat torus the part of a pair along `j, k` sees the
derivatives shifted by `2 c i` along the first coordinate, so for `0 ≤ c` the only eigenvalue in
`(0, 2π - 2c)` is `2c`, with four constant eigenvectors.  Along `c = 3π t / 8`, `0 ≤ t ≤ 1`, after
a shift by `π/2` these four cross zero upwards once and nothing else comes near zero.

* `InstantonFloer.Closed.mem_range_abelianEigen`: the eigenvectors.
* `InstantonFloer.Closed.isSpectralFlow_abelianForm`: the flow is `4`.
-/

open scoped Manifold ContDiff Quaternion Real
open Set
open Manifold.FlatTorus (proj)

noncomputable section

namespace InstantonFloer.Closed

/-- The constant connection `(c i, 0, 0)` of the torus. -/
def abelianForm (c : ℝ) : Form (Manifold.FlatTorus 3) :=
  fun a _ => if a = 0 then c • SingularInstanton.imUnit 0 else 0

/-- It is a connection. -/
theorem isConnection_abelianForm (c : ℝ) : IsConnection (abelianForm c) :=
  fun a => ⟨contMDiff_const, fun _ => by
    fin_cases a <;> simp [abelianForm, imUnit_re]⟩

/-- The quaternion `x j + y k`. -/
def jkPart (x y : ℝ) : ℍ[ℝ] := x • SingularInstanton.imUnit 1 + y • SingularInstanton.imUnit 2

/-- The real part of `x j + y k`. -/
@[simp] theorem re_jkPart (x y : ℝ) : (jkPart x y).re = 0 := by
  simp [jkPart, imUnit_re]

/-- The component along `i` of `x j + y k`. -/
@[simp] theorem imI_jkPart (x y : ℝ) : (jkPart x y).imI = 0 := by
  simp [jkPart, imUnit_imI]

/-- The component along `j` of `x j + y k`. -/
@[simp] theorem imJ_jkPart (x y : ℝ) : (jkPart x y).imJ = x := by
  simp [jkPart, imUnit_imJ]

/-- The component along `k` of `x j + y k`. -/
@[simp] theorem imK_jkPart (x y : ℝ) : (jkPart x y).imK = y := by
  simp [jkPart, imUnit_imK]

/-- The four constant pairs that are eigenvectors for `2c` at `(c i, 0, 0)`. -/
def abelianEigen : (Fin 4 → ℝ) →ₗ[ℝ] Pair (Manifold.FlatTorus 3) where
  toFun v := (fun _ => jkPart (v 1) (-v 0), fun a _ =>
    (![jkPart (v 0) (v 1), jkPart (v 3) (-v 2), jkPart (v 2) (v 3)] : Fin 3 → ℍ[ℝ]) a)
  map_add' v w := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp only [jkPart, Pi.add_apply, Prod.fst_add, neg_add, add_smul]
      abel
    · fin_cases a <;>
        · simp only [jkPart, Pi.add_apply, Prod.snd_add, neg_add, add_smul, Fin.zero_eta,
            Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          abel
  map_smul' r v := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [jkPart, mul_smul]
    · fin_cases a <;> simp [jkPart, mul_smul]

/-- The pairs are smooth. -/
theorem isSmoothPair_abelianEigen (v : Fin 4 → ℝ) : IsSmoothPair (abelianEigen v) :=
  ⟨contMDiff_const, fun _ => re_jkPart _ _, fun a => ⟨contMDiff_const, fun _ => by
    fin_cases a <;> exact re_jkPart _ _⟩⟩

/-- The embedding is injective. -/
theorem abelianEigen_injective : Function.Injective abelianEigen := by
  intro v w h
  have h0 : jkPart (v 0) (v 1) = jkPart (w 0) (w 1) :=
    congrFun (congrFun (congrArg Prod.snd h) 0) (0 : Manifold.FlatTorus 3)
  have h2 : jkPart (v 2) (v 3) = jkPart (w 2) (w 3) :=
    congrFun (congrFun (congrArg Prod.snd h) 2) (0 : Manifold.FlatTorus 3)
  funext i
  fin_cases i
  · simpa using congrArg QuaternionAlgebra.imJ h0
  · simpa using congrArg QuaternionAlgebra.imK h0
  · simpa using congrArg QuaternionAlgebra.imJ h2
  · simpa using congrArg QuaternionAlgebra.imK h2

/-- The extended Hessian on constant pairs is algebraic. -/
theorem extendedHessian_abelianForm_const (c : ℝ) (f : ℍ[ℝ]) (G : Fin 3 → ℍ[ℝ]) :
    extendedHessian torusModel (abelianForm c) (fun _ => f, fun a _ => G a) =
      (fun _ => -⁅c • SingularInstanton.imUnit 0, G 0⁆,
        fun a _ => (![⁅c • SingularInstanton.imUnit 0, f⁆,
          -⁅c • SingularInstanton.imUnit 0, G 2⁆,
          ⁅c • SingularInstanton.imUnit 0, G 1⁆] : Fin 3 → ℍ[ℝ]) a) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [extendedHessian, covAdjoint, torusModel_deriv_const, torusModel_frameDivergence,
      abelianForm, Ring.lie_def]
  · fin_cases a <;>
      simp [extendedHessian, covDeriv, starCovCurl, torusModel_deriv_const,
        torusModel_structureFunction, abelianForm, Ring.lie_def]

/-- The four pairs are eigenvectors for `2c`. -/
theorem extendedHessian_abelianEigen (c : ℝ) (v : Fin 4 → ℝ) :
    extendedHessian torusModel (abelianForm c) (abelianEigen v) = (2 * c) • abelianEigen v := by
  have e : abelianEigen v = ((fun _ => (abelianEigen v).1 0, fun a _ => (abelianEigen v).2 a 0) :
      Pair (Manifold.FlatTorus 3)) := by
    refine Prod.ext rfl (funext fun a => ?_)
    fin_cases a <;> rfl
  rw [e, extendedHessian_abelianForm_const, ← e]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · ext <;> simp [abelianEigen, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Ring.lie_def] <;> ring
  · fin_cases a <;> ext <;> simp [abelianEigen, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Ring.lie_def] <;> ring

/-- A smooth eigenpair for a number below the gap is constant. -/
theorem eq_const_of_extendedHessian_abelianForm_eq_smul {c μ : ℝ}
    {u : Pair (Manifold.FlatTorus 3)} (hc : 0 ≤ c) (hgap : |μ| < 2 * π - 2 * c)
    (hu : IsSmoothPair u) (h : extendedHessian torusModel (abelianForm c) u = μ • u)
    (q : Manifold.FlatTorus 3) : u.1 q = u.1 0 ∧ ∀ a, u.2 a q = u.2 a 0 := by
  let T : Fin 3 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun j =>
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (abelianForm c j 0) -
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (abelianForm c j 0)
  have hT : ∀ j v, T j v = ⁅abelianForm c j 0, v⁆ := fun j v => by simp [T, Ring.lie_def]
  let p : ℍ[ℝ] →L[ℝ] ℂ := Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap
    { toFun := fun v => v.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
  let r : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v => (⟨v.imJ, v.imK⟩ : ℂ), map_add' := fun _ _ => rfl,
      map_smul' := fun m v => by apply Complex.ext <;> simp }
  have hp' : ∀ v : ℍ[ℝ], p v = (v.imI : ℂ) := fun _ => rfl
  have hr' : ∀ v : ℍ[ℝ], r v = (⟨v.imJ, v.imK⟩ : ℂ) := fun _ => rfl
  set a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun i => u.2 i ∘ proj with ha
  set b : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun z => -u.1 (proj z) with hb
  have hsm : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w →
      ContDiff ℝ 1 (w ∘ proj) := fun hw =>
    ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1 hw).of_le (by simp)
  have hac : ∀ i, ContDiff ℝ 1 (a i) := fun i => hsm (hu.2.2 i).1
  have hbc : ContDiff ℝ 1 b := (hsm hu.1).neg
  have hper : ∀ (w : Manifold.FlatTorus 3 → ℍ[ℝ]) (j : Fin 3) (z : EuclideanSpace ℝ (Fin 3)),
      w (proj (z + EuclideanSpace.single j 1)) = w (proj z) := fun w j z => by
    rw [Manifold.FlatTorus.proj_add_single_one]
  have hfb : ∀ z v, fderiv ℝ b z v = -fderiv ℝ (u.1 ∘ proj) z v := fun z v => by
    rw [hb, show (fun z => -u.1 (proj z)) = -(u.1 ∘ proj) from rfl, fderiv_neg]
    rfl
  have hA : ∀ j z, abelianForm c j (proj z) = abelianForm c j 0 := fun _ _ => rfl
  have key := fun (τ : Fin 3 → ℝ) (φ : ℍ[ℝ] →L[ℝ] ℂ)
      (hτ : ∀ n : Fin 3 → ℤ, n ≠ 0 → μ ^ 2 ≠ ∑ j, (2 * π * n j + τ j) ^ 2)
      (hφ : ∀ (j : Fin 3) (v : ℍ[ℝ]), φ (T j v) = Complex.I * τ j * φ v) =>
    UnitAddTorus.eq_of_periodic_twisted_curl_sub_grad_eq_smul hτ T φ hφ (a := a) (b := b) hac hbc
      (fun i j z => hper _ j z) (fun j z => congrArg Neg.neg (hper u.1 j z))
      (fun i z => by
        have h' := congrFun (congrFun (congrArg Prod.snd h) i) (proj z)
        simp only [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction,
          zero_smul, Finset.sum_const_zero, sub_zero, torusModel_deriv_proj, Prod.smul_snd,
          Pi.smul_apply, hA, ← hT] at h'
        rw [hfb]
        simp only [ha, hb, Function.comp_apply, map_neg]
        refine Eq.trans ?_ h'
        abel)
      (fun z => by
        have h' := congrFun (congrArg Prod.fst h) (proj z)
        simp only [extendedHessian, covAdjoint, torusModel_frameDivergence, zero_smul, add_zero,
          torusModel_deriv_proj, Prod.smul_fst, Pi.smul_apply, hA, ← hT] at h'
        simp only [ha, hb, Function.comp_apply, smul_neg]
        exact neg_eq_iff_eq_neg.1 h')
  have hsum : ∀ (τ₀ : ℝ), |τ₀| ≤ 2 * c → ∀ n : Fin 3 → ℤ, n ≠ 0 →
      μ ^ 2 ≠ ∑ j, (2 * π * n j + (![τ₀, 0, 0] : Fin 3 → ℝ) j) ^ 2 := by
    intro τ₀ hτ n hn he
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra hcon
      exact hn (funext fun j => not_not.mp (not_exists.mp hcon j))
    have hj1 : (1 : ℝ) ≤ |(n j : ℝ)| := by
      exact_mod_cast Int.one_le_abs hj
    have hterm : 2 * π - 2 * c ≤ |2 * π * n j + (![τ₀, 0, 0] : Fin 3 → ℝ) j| := by
      have hle : |(![τ₀, 0, 0] : Fin 3 → ℝ) j| ≤ 2 * c := by
        fin_cases j <;> simp <;> linarith
      have h2 : 2 * π ≤ |2 * π * n j| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have := abs_sub_abs_le_abs_sub (2 * π * n j) (-(![τ₀, 0, 0] : Fin 3 → ℝ) j)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have hle2 : |μ| ^ 2 < |2 * π * n j + (![τ₀, 0, 0] : Fin 3 → ℝ) j| ^ 2 :=
      pow_lt_pow_left₀ (hgap.trans_le hterm) (abs_nonneg μ) two_ne_zero
    rw [sq_abs, sq_abs, he] at hle2
    exact hle2.not_ge (Finset.single_le_sum
      (f := fun j => (2 * π * n j + (![τ₀, 0, 0] : Fin 3 → ℝ) j) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j))
  have h1 := key ![0, 0, 0] p (hsum 0 (by simpa using hc)) fun j v => by
    fin_cases j <;> simp [hT, hp', abelianForm, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Ring.lie_def]
  have h2 := key ![2 * c, 0, 0] r (hsum (2 * c) (by rw [abs_of_nonneg (by linarith)])) fun j v => by
    fin_cases j <;> apply Complex.ext <;>
      simp [hT, hr', abelianForm, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Ring.lie_def] <;> ring
  have hext : ∀ v w : ℍ[ℝ], v.re = 0 → w.re = 0 → p v = p w → r v = r w → v = w := by
    intro v w hv hw hp hr
    ext
    · rw [hv, hw]
    · simpa [hp'] using hp
    · exact congrArg Complex.re hr
    · exact congrArg Complex.im hr
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have h0 : proj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := Manifold.FlatTorus.proj_zero
  refine ⟨?_, fun i => ?_⟩
  · have e1 := h1.2 z
    have e2 := h2.2 z
    simp only [hb, map_neg, neg_inj, h0] at e1 e2
    exact hext _ _ (hu.2.1 _) (hu.2.1 _) e1 e2
  · have e1 := h1.1 i z
    have e2 := h2.1 i z
    simp only [ha, Function.comp_apply, h0] at e1 e2
    exact hext _ _ ((hu.2.2 i).2 _) ((hu.2.2 i).2 _) e1 e2

/-- Below the gap the positive eigenvalues at `(c i, 0, 0)`, `0 ≤ c`, are `2c` alone, with the four
constant eigenvectors. -/
theorem mem_range_abelianEigen {c μ : ℝ} {u : Pair (Manifold.FlatTorus 3)} (hc : 0 ≤ c)
    (hμ : 0 < μ) (hgap : μ < 2 * π - 2 * c) (hu : IsSmoothPair u)
    (h : extendedHessian torusModel (abelianForm c) u = μ • u) :
    u ∈ LinearMap.range abelianEigen ∧ (μ ≠ 2 * c → u = 0) := by
  have hcst := eq_const_of_extendedHessian_abelianForm_eq_smul hc (by rwa [abs_of_pos hμ]) hu h
  set f := u.1 0 with hf
  set G : Fin 3 → ℍ[ℝ] := fun a => u.2 a 0 with hG
  have hu' : u = ((fun _ => f, fun a _ => G a) : Pair (Manifold.FlatTorus 3)) :=
    Prod.ext (funext fun q => (hcst q).1) (funext fun a => funext fun q => (hcst q).2 a)
  rw [hu', extendedHessian_abelianForm_const] at h
  have e := congrFun (congrArg Prod.fst h) 0
  have e0 := congrFun (congrFun (congrArg Prod.snd h) 0) 0
  have e1 := congrFun (congrFun (congrArg Prod.snd h) 1) 0
  have e2 := congrFun (congrFun (congrArg Prod.snd h) 2) 0
  have hfi := congrArg QuaternionAlgebra.imI e
  have hfj := congrArg QuaternionAlgebra.imJ e
  have hfk := congrArg QuaternionAlgebra.imK e
  have h0i := congrArg QuaternionAlgebra.imI e0
  have h0j := congrArg QuaternionAlgebra.imJ e0
  have h0k := congrArg QuaternionAlgebra.imK e0
  have h1i := congrArg QuaternionAlgebra.imI e1
  have h1j := congrArg QuaternionAlgebra.imJ e1
  have h1k := congrArg QuaternionAlgebra.imK e1
  have h2i := congrArg QuaternionAlgebra.imI e2
  have h2j := congrArg QuaternionAlgebra.imJ e2
  have h2k := congrArg QuaternionAlgebra.imK e2
  simp [Ring.lie_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] at hfi hfj hfk h0i h0j h0k h1i h1j h1k h2i h2j h2k
  have hfr : f.re = 0 := hu.2.1 0
  have hGr : ∀ a, (G a).re = 0 := fun a => (hu.2.2 a).2 0
  have hm : μ ≠ 0 := hμ.ne'
  have hfi' : f.imI = 0 := by rcases hfi with hfi | hfi <;> first | exact hfi | exact absurd hfi hm
  have h0i' : (G 0).imI = 0 := by rcases h0i with hh | hh <;> first | exact hh | exact absurd hh hm
  have h1i' : (G 1).imI = 0 := by rcases h1i with hh | hh <;> first | exact hh | exact absurd hh hm
  have h2i' : (G 2).imI = 0 := by rcases h2i with hh | hh <;> first | exact hh | exact absurd hh hm
  have hm2 : 0 < μ + 2 * c := by linarith
  have kill : ∀ x y : ℝ, 2 * c * x = μ * y → 2 * c * y = μ * x → x = y := fun x y hx hy =>
    mul_left_cancel₀ hm2.ne' (by linarith)
  have a0 : (G 0).imK = f.imJ := kill _ _ (by linarith) (by linarith)
  have b0 : -(G 0).imJ = f.imK := kill _ _ (by linarith) (by linarith)
  have a1 : (G 2).imK = (G 1).imJ := kill _ _ (by linarith) (by linarith)
  have b1 : -(G 2).imJ = (G 1).imK := kill _ _ (by linarith) (by linarith)
  refine ⟨⟨![(G 0).imJ, (G 0).imK, (G 2).imJ, (G 2).imK], ?_⟩, fun hne => ?_⟩
  · rw [hu']
    refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
    · ext <;> simp [abelianEigen, hfr, hfi', a0, b0]
    · fin_cases a <;> ext <;> simp [abelianEigen, hGr, h0i', h1i', h2i', a1, b1]
  · have hz : ∀ x : ℝ, 2 * c * x = μ * x → x = 0 := fun x hx =>
      (mul_eq_zero.1 (show (μ - 2 * c) * x = 0 by linarith)).resolve_left (sub_ne_zero.2 hne)
    have z1 : f.imJ = 0 := hz _ (by linear_combination hfj - 2 * c * a0)
    have z2 : f.imK = 0 := hz _ (by linear_combination hfk - 2 * c * b0)
    have z3 : (G 1).imJ = 0 := hz _ (by linear_combination h1j - 2 * c * a1)
    have z4 : (G 1).imK = 0 := hz _ (by linear_combination h1k - 2 * c * b1)
    rw [hu']
    refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
    · ext <;> simp [hfr, hfi', z1, z2]
    · fin_cases a <;> ext <;> simp [hGr, h0i', h1i', h2i'] <;> linarith

/-- **Four eigenvalues cross.**  A family whose eigenvectors are the smooth eigenpairs of
`L - π/2` at `(3π t/8 i, 0, 0)` has spectral flow `4` over `[0, 1]`. -/
theorem isSpectralFlow_abelianForm
    (D : ℝ → (Pair (Manifold.FlatTorus 3) →ₗ.[ℝ] Pair (Manifold.FlatTorus 3)))
    (hD : ∀ t μ u, u ∈ SpectralFlow.eigenspace (D t) μ ↔ IsSmoothPair u ∧
      extendedHessian torusModel (abelianForm (3 * π / 8 * t)) u = (μ + π / 2) • u) :
    SpectralFlow.IsSpectralFlow D 0 1 4 := by
  classical
  have hπ := Real.pi_pos
  -- no eigenvalue in the window on the first quarter
  have hfirst : SpectralFlow.IsSpectralFlow D 0 (1 / 4) 0 := by
    have h := SpectralFlow.isSpectralFlow_of_eigenspace_eq_map
      (0 : (Fin 0 → ℝ) →ₗ[ℝ] Pair (Manifold.FlatTorus 3))
      (fun v w _ => Subsingleton.elim v w) (Pi.basisFun ℝ (Fin 0)) (fun _ => 0)
      (fun _ i => i.elim0) (fun _ i => i.elim0) D (α := 0) (β := 1 / 4) (a := π / 8) (by norm_num)
      (by positivity) (fun _ _ i => i.elim0) (fun i => i.elim0) (fun t ht μ hμ => by
        rw [Submodule.map_zero, eq_bot_iff]
        intro u hu
        obtain ⟨hs, he⟩ := (hD t μ u).1 hu
        obtain ⟨ht0, ht1⟩ := ht
        obtain ⟨hm0, hm1⟩ := hμ
        have hp : π * t ≤ π / 4 := by nlinarith
        exact Submodule.mem_bot ℝ |>.2 ((mem_range_abelianEigen (by positivity) (by linarith)
          (by linarith) hs he).2 (by intro he'; linarith)))
    simpa using h
  -- the four eigenvalues afterwards
  have hsecond : SpectralFlow.IsSpectralFlow D (1 / 4) 1 4 := by
    set d : ℝ → Fin 4 → ℝ := fun t _ => 3 * π / 4 * t - π / 2 with hd
    have h := SpectralFlow.isSpectralFlow_of_eigenspace_eq_map abelianEigen abelianEigen_injective
      (Pi.basisFun ℝ (Fin 4)) (fun t => (3 * π / 4 * t - π / 2) • (1 : Module.End ℝ (Fin 4 → ℝ)))
      d (fun t i => by simp [hd]) D (α := 1 / 4) (β := 1) (a := π / 3) (by norm_num) (by positivity)
      (fun t ht i => by
        obtain ⟨ht0, ht1⟩ := ht
        rw [hd, abs_lt]
        constructor <;> nlinarith)
      (fun i => by fun_prop) (fun t ht μ hμ => by
        obtain ⟨ht0, ht1⟩ := ht
        obtain ⟨hm0, hm1⟩ := hμ
        have hp0 : π / 4 ≤ π * t := by nlinarith
        have hp1 : π * t ≤ π := by nlinarith
        ext u
        rw [hD, Submodule.mem_map]
        constructor
        · rintro ⟨hs, he⟩
          obtain ⟨⟨v, rfl⟩, hz⟩ := mem_range_abelianEigen (by positivity) (by linarith)
            (by linarith) hs he
          refine ⟨v, Module.End.mem_eigenspace_iff.2 ?_, rfl⟩
          by_cases hμ' : μ + π / 2 = 2 * (3 * π / 8 * t)
          · simp [show 3 * π / 4 * t - π / 2 = μ by linarith]
          · simp [abelianEigen_injective ((hz hμ').trans abelianEigen.map_zero.symm)]
        · rintro ⟨v, hv, rfl⟩
          refine ⟨isSmoothPair_abelianEigen v, ?_⟩
          rw [Module.End.mem_eigenspace_iff] at hv
          simp only [LinearMap.smul_apply, Module.End.one_apply] at hv
          rcases eq_or_ne v 0 with rfl | hv0
          · rw [extendedHessian_abelianEigen]
            simp
          · rw [extendedHessian_abelianEigen]
            congr 1
            have := smul_left_injective ℝ hv0 hv
            linarith)
    have h1 : {i : Fin 4 | 0 ≤ d 1 i} = univ := eq_univ_of_forall fun i => by
      show (0 : ℝ) ≤ 3 * π / 4 * 1 - π / 2
      linarith
    have h0 : {i : Fin 4 | 0 ≤ d (1 / 4) i} = ∅ := by
      ext i
      simp only [hd, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      linarith
    rw [h1, h0] at h
    simpa using h
  simpa using hfirst.append hsecond

end InstantonFloer.Closed
