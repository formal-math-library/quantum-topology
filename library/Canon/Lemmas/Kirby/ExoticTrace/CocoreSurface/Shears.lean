/-
Finitely many graphs over a small disc made horizontal by shears of the fibres.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Straightening graphs by shears

Finitely many smooth graphs over a neighbourhood of a point of the plane, with different values at
the point, are carried to constant graphs with any different values by a diffeomorphism of
`ℂ × ℂ` which keeps the first coordinate and is the identity over the complement of a given disc.
It is a composite of shears along the real and the imaginary axis of the fibre, with interpolating
polynomials as coefficients.

## Main results

* `Kirby.ExoticTrace.exists_straightening`: the diffeomorphism.
-/

open Set Metric Function Filter
open scoped Topology ContDiff

noncomputable section

namespace Kirby.ExoticTrace

/-- A diffeomorphism of `ℂ × ℂ` over the plane, the identity over the complement of a disc. -/
def IsFibred (a₀ : ℂ) (δ : ℝ) (M : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∃ M' : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ M' ∧ LeftInverse M' M ∧
    RightInverse M' M ∧ (∀ x, (M x).1 = x.1) ∧ ∀ x, δ ≤ dist x.1 a₀ → M x = x

variable {a₀ : ℂ} {δ : ℝ} {M N : ℂ × ℂ → ℂ × ℂ}

/-- Composites of fibred diffeomorphisms are fibred. -/
theorem IsFibred.comp (hN : IsFibred a₀ δ N) (hM : IsFibred a₀ δ M) :
    IsFibred a₀ δ (N ∘ M) := by
  obtain ⟨M', h1, h2, h3, h4, h5, h6⟩ := hM
  obtain ⟨N', g1, g2, g3, g4, g5, g6⟩ := hN
  refine ⟨M' ∘ N', g1.comp h1, h2.comp g2, fun x => ?_, fun x => ?_, fun x => (g5 _).trans (h5 x),
    fun x hx => ?_⟩
  · simp only [comp_apply, g3 (M x), h3 x]
  · simp only [comp_apply, h4 (N' x), g4 x]
  · rw [comp_apply, h6 x hx, g6 x hx]

/-- Inverses of fibred diffeomorphisms are fibred. -/
theorem IsFibred.exists_inverse (hM : IsFibred a₀ δ M) :
    ∃ M', IsFibred a₀ δ M' ∧ ∀ x, M' (M x) = x := by
  obtain ⟨M', h1, h2, h3, h4, h5, h6⟩ := hM
  refine ⟨M', ⟨M, h2, h1, h4, h3, fun x => ?_, fun x hx => ?_⟩, h3⟩
  · conv_rhs => rw [← h4 x]
    exact (h5 _).symm
  · conv_lhs => rw [← h6 x hx]
    exact h3 x

/-- The differential of a fibred diffeomorphism is injective. -/
theorem IsFibred.injective_fderiv (hM : IsFibred a₀ δ M) (x : ℂ × ℂ) :
    Injective (fderiv ℝ M x) := by
  obtain ⟨M', h1, h2, h3, -⟩ := hM
  have h := fderiv_comp x (h2.differentiable (by simp) _) (h1.differentiable (by simp) x)
  rw [show M' ∘ M = id from funext h3, fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ M' (M x)) fun v => (DFunLike.congr_fun h v).symm

/-- The shear of the real axis of the fibre. -/
def shearRe (φ : ℂ × ℝ → ℝ) (x : ℂ × ℂ) : ℂ × ℂ := (x.1, x.2 + (φ (x.1, x.2.im) : ℂ))

/-- The shear of the imaginary axis of the fibre. -/
def shearIm (φ : ℂ × ℝ → ℝ) (x : ℂ × ℂ) : ℂ × ℂ := (x.1, x.2 + (φ (x.1, x.2.re) : ℂ) * Complex.I)

/-- A shear of the real axis over a disc is fibred. -/
theorem isFibred_shearRe {φ : ℂ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ a s, δ ≤ dist a a₀ → φ (a, s) = 0) : IsFibred a₀ δ (shearRe φ) := by
  have hs : ∀ ψ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ (shearRe ψ) := fun ψ hψ =>
    contDiff_fst.prodMk (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
      (hψ.comp (contDiff_fst.prodMk (Complex.imCLM.contDiff.comp contDiff_snd)))))
  refine ⟨shearRe fun y => -φ y, hs φ hφ, hs _ hφ.neg, fun x => ?_, fun x => ?_, fun x => rfl,
    fun x hx => ?_⟩
  · simp [shearRe]
  · simp [shearRe]
  · simp [shearRe, h0 x.1 _ hx]

/-- A shear of the imaginary axis over a disc is fibred. -/
theorem isFibred_shearIm {φ : ℂ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ a s, δ ≤ dist a a₀ → φ (a, s) = 0) : IsFibred a₀ δ (shearIm φ) := by
  have hs : ∀ ψ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ (shearIm ψ) := fun ψ hψ =>
    contDiff_fst.prodMk (contDiff_snd.add ((Complex.ofRealCLM.contDiff.comp
      (hψ.comp (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)))).mul
        contDiff_const))
  refine ⟨shearIm fun y => -φ y, hs φ hφ, hs _ hφ.neg, fun x => ?_, fun x => ?_, fun x => rfl,
    fun x hx => ?_⟩
  · simp [shearIm]
  · simp [shearIm]
  · simp [shearIm, h0 x.1 _ hx]

variable {ι : Type*} [Finite ι]

/-- **Interpolation with a cut-off.**  Values prescribed at finitely many moving points of the
line, different at `a₀`, are taken near `a₀` by a smooth function which vanishes over the
complement of the disc. -/
theorem exists_interpolation (hδ : 0 < δ) {x v : ι → ℂ → ℝ}
    (hx : ∀ i, ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (x i) a)
    (hv : ∀ i, ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (v i) a) (hne : Injective fun i => x i a₀) :
    ∃ φ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ a s, δ ≤ dist a a₀ → φ (a, s) = 0) ∧
      ∀ i, ∀ᶠ a in 𝓝 a₀, φ (a, x i a) = v i a := by
  classical
  have := Fintype.ofFinite ι
  have hdist : ∀ p : ι × ι, ∀ᶠ a in 𝓝 a₀, p.1 ≠ p.2 → x p.1 a ≠ x p.2 a := fun p => by
    rcases eq_or_ne p.1 p.2 with h | h
    · exact .of_forall fun _ hn => absurd h hn
    · have : ∀ᶠ a in 𝓝 a₀, x p.1 a - x p.2 a ≠ 0 :=
        ((hx p.1).self_of_nhds.continuousAt.sub
          (hx p.2).self_of_nhds.continuousAt).eventually_ne (sub_ne_zero.2 (hne.ne h))
      exact this.mono fun a ha _ => sub_ne_zero.1 ha
  obtain ⟨ρ, hρ, hρg⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hx).and ((eventually_all.2 hv).and (eventually_all.2 hdist)))
  let χ : ContDiffBump a₀ := ⟨min ρ δ / 4, min ρ δ / 2, by positivity, by
    linarith [lt_min hρ hδ]⟩
  let F : ℂ × ℝ → ℝ := fun y => ∑ i, v i y.1 *
    ∏ j ∈ Finset.univ.erase i, (y.2 - x j y.1) / (x i y.1 - x j y.1)
  have hout : ∀ a, min ρ δ / 2 ≤ dist a a₀ → χ a = 0 := fun a ha => χ.zero_of_le_dist ha
  refine ⟨fun y => χ y.1 * F y, contDiff_iff_contDiffAt.2 fun y => ?_, fun a s ha => ?_,
    fun i => ?_⟩
  · by_cases hy : dist y.1 a₀ < ρ
    · obtain ⟨h1, h2, h3⟩ := hρg hy
      refine (χ.contDiff.contDiffAt.comp y contDiffAt_fst).mul (ContDiffAt.sum fun i _ => ?_)
      refine ((h2 i).comp y contDiffAt_fst).mul (contDiffAt_prod fun j hj => ?_)
      exact (contDiffAt_snd.sub ((h1 j).comp y contDiffAt_fst)).div
        (((h1 i).comp y contDiffAt_fst).sub ((h1 j).comp y contDiffAt_fst))
        (sub_ne_zero.2 (h3 (i, j) (Finset.ne_of_mem_erase hj).symm))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h : ∀ᶠ z : ℂ × ℝ in 𝓝 y, min ρ δ / 2 < dist z.1 a₀ :=
        (continuousAt_const).eventually_lt
          ((continuous_fst.dist continuous_const).continuousAt)
          (by linarith [min_le_left ρ δ, not_lt.1 hy])
      filter_upwards [h] with z hz
      simp [hout z.1 hz.le]
  · show χ a * _ = 0
    rw [hout a (by linarith [min_le_right ρ δ]), zero_mul]
  · filter_upwards [ball_mem_nhds a₀ hρ,
      closedBall_mem_nhds a₀ (show 0 < min ρ δ / 4 by positivity)] with a ha ha'
    obtain ⟨-, -, h3⟩ := hρg ha
    rw [χ.one_of_mem_closedBall ha', one_mul]
    refine (Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)).trans ?_
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hk, Finset.mem_univ i⟩) (by simp),
        mul_zero]
    · rw [Finset.prod_eq_one fun j hj => div_self (sub_ne_zero.2
        (h3 (i, j) (Finset.ne_of_mem_erase hj).symm)), mul_one]

/-- Graphs with different values are carried to the diagonal points `n i + n i * I`. -/
theorem exists_straightening_diagonal (hδ : 0 < δ) {h : ι → ℂ → ℂ}
    (hh : ∀ i, ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (h i) a) (hinj : Injective fun i => h i a₀)
    {n : ι → ℝ} (hn : Injective n) :
    ∃ M, IsFibred a₀ δ M ∧ ∀ i, ∀ᶠ a in 𝓝 a₀, M (a, h i a) = (a, ⟨n i, n i⟩) := by
  classical
  have := Fintype.ofFinite ι
  -- a shear after which the real parts differ
  set b := fun i => h i a₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i j, i ≠ j → (b i).re + c * (b i).im ≠ (b j).re + c * (b j).im := by
    obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finset
      ((Finset.univ : Finset (ι × ι)).image fun p =>
        ((b p.2).re - (b p.1).re) / ((b p.1).im - (b p.2).im))
    refine ⟨c, fun i j hij e => ?_⟩
    by_cases him : (b i).im = (b j).im
    · exact hij (hinj (Complex.ext (by rw [him] at e; linarith) him))
    · refine hc (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, ?_⟩)
      rw [div_eq_iff (sub_ne_zero.2 him)]
      linarith
  let χ : ContDiffBump a₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let φ₁ : ℂ × ℝ → ℝ := fun y => χ y.1 * (c * y.2)
  have hφ₁ : ContDiff ℝ ∞ φ₁ :=
    (χ.contDiff.comp contDiff_fst).mul (contDiff_const.mul contDiff_snd)
  have hM₁ : IsFibred a₀ δ (shearRe φ₁) := isFibred_shearRe hφ₁ fun a s ha => by
    simp [φ₁, χ.zero_of_le_dist (show χ.rOut ≤ dist a a₀ by show δ / 2 ≤ _; linarith)]
  let h₁ : ι → ℂ → ℂ := fun i a => h i a + ((c * (h i a).im : ℝ) : ℂ)
  have he₁ : ∀ i, ∀ᶠ a in 𝓝 a₀, shearRe φ₁ (a, h i a) = (a, h₁ i a) := fun i => by
    filter_upwards [closedBall_mem_nhds a₀ (show 0 < δ / 4 by positivity)] with a ha
    simp [shearRe, φ₁, h₁, χ.one_of_mem_closedBall ha]
  have hh₁ : ∀ i, ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (h₁ i) a := fun i => (hh i).mono fun a ha =>
    ha.add (Complex.ofRealCLM.contDiff.contDiffAt.comp a
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp a ha)))
  -- then the imaginary parts are set
  obtain ⟨φ₂, hφ₂, h₂0, hφ₂v⟩ := exists_interpolation (x := fun i a => (h₁ i a).re)
    (v := fun i a => n i - (h₁ i a).im) hδ
    (fun i => (hh₁ i).mono fun a ha => Complex.reCLM.contDiff.contDiffAt.comp a ha)
    (fun i => (hh₁ i).mono fun a ha =>
      contDiffAt_const.sub (Complex.imCLM.contDiff.contDiffAt.comp a ha))
    (fun i j e => by
      by_contra hij
      exact hc i j hij (by simpa [h₁, b] using e))
  -- then the real parts are set
  obtain ⟨φ₃, hφ₃, h₃0, hφ₃v⟩ := exists_interpolation (x := fun i (_ : ℂ) => n i)
    (v := fun i a => n i - (h₁ i a).re) hδ (fun i => .of_forall fun _ => contDiffAt_const)
    (fun i => (hh₁ i).mono fun a ha =>
      contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp a ha)) hn
  refine ⟨shearRe φ₃ ∘ shearIm φ₂ ∘ shearRe φ₁, (isFibred_shearRe hφ₃ h₃0).comp
    ((isFibred_shearIm hφ₂ h₂0).comp hM₁), fun i => ?_⟩
  filter_upwards [he₁ i, hφ₂v i, hφ₃v i] with a ha1 ha2 ha3
  simp only [comp_apply, ha1]
  have e2 : shearIm φ₂ (a, h₁ i a) = (a, ⟨(h₁ i a).re, n i⟩) := by
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [shearIm, ha2]
  rw [e2]
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [shearRe, ha3]

/-- **Straightening.**  Graphs with different values at `a₀` are carried, near `a₀`, to constant
graphs with any different values by a fibred diffeomorphism which is the identity over the
complement of a disc at `a₀`. -/
theorem exists_straightening (hδ : 0 < δ) {h : ι → ℂ → ℂ}
    (hh : ∀ i, ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (h i) a) (hinj : Injective fun i => h i a₀)
    {q : ι → ℂ} (hq : Injective q) :
    ∃ M, IsFibred a₀ δ M ∧ ∀ i, ∀ᶠ a in 𝓝 a₀, M (a, h i a) = (a, q i) := by
  have := Fintype.ofFinite ι
  set n : ι → ℝ := fun i => (Fintype.equivFin ι i : ℕ)
  have hn : Injective n := Nat.cast_injective.comp (Fin.val_injective.comp (Equiv.injective _))
  obtain ⟨M, hM, hMe⟩ := exists_straightening_diagonal hδ hh hinj hn
  obtain ⟨N, hN, hNe⟩ := exists_straightening_diagonal (a₀ := a₀) hδ
    (h := fun i (_ : ℂ) => q i) (fun i => .of_forall fun _ => contDiffAt_const) hq hn
  obtain ⟨N', hN', hNN⟩ := hN.exists_inverse
  refine ⟨N' ∘ M, hN'.comp hM, fun i => ?_⟩
  filter_upwards [hMe i, hNe i] with a h1 h2
  rw [comp_apply, h1, ← h2, hNN]

end Kirby.ExoticTrace

end
