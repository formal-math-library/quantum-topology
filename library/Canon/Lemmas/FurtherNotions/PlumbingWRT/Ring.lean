/-
A coloured ring around a coloured strand multiplies the threading by a number.
-/
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Basic
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.LensSpace.Framings
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.SolidTorusJonesWenzl
import Canon.Lemmas.Skein.ThickenedImages

/-!
# A ring around a strand

In the open solid torus the meridian of a boundary torus encircles the core.  Threaded by any
polynomial `P` around a strand threaded by the Chebyshev polynomial `S_a` it multiplies the
threading by the value of `P` at `-(A^(2a+2) + A^(-(2a+2)))`.  The same holds in every oriented
3-manifold for the images of the two bands under a chart of the open solid torus, whatever bands
lie outside the chart.

## Main definitions and results

* `FurtherNotions.PlumbingWRT.ringBand`, `FurtherNotions.PlumbingWRT.strandBand`: the two bands.
* `FurtherNotions.PlumbingWRT.thread_update_ringBand`: the ring in a 3-manifold.
-/

open Set Function Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

open QuantumTorus

section Algebra

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- In the skein module of the open solid torus a polynomial in the meridian of the boundary torus
acts on the Chebyshev polynomial `S_a` of the longitude by its value at
`-(A^(2a+2) + A^(-(2a+2)))`. -/
theorem map_shell_aeval_meridian_mul (P : R[X]) (a : ℕ) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation annulusOrientation) R A Lens.shell
        (aeval (torusThreaded R A (0, 1)) P *
          aeval (torusThreaded R A (1, 0)) (Chebyshev.S R a)) =
      P.eval (-((A : R) ^ (2 * a + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * a + 2))) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A Lens.shell
          (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R a)) := by
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A)
  have hact : ∀ (Q : R[X]) (w : SolidTorusSkein R A) (μ : R),
      threaded A detForm (0, 1) • w = μ • w →
        aeval (threaded A detForm (0, 1)) Q • w = Q.eval μ • w := by
    intro Q w μ hw
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_smul, hp, hq, eval_add, add_smul]
    | monomial n r =>
      have hpow : ∀ n : ℕ, threaded A detForm (0, 1) ^ n • w = μ ^ n • w := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, mul_smul, hw, smul_algebra_smul_comm, ih, smul_smul, pow_succ,
            mul_comm]
      rw [aeval_monomial, mul_smul, hpow, algebraMap_smul, smul_smul, eval_monomial]
  have hP : torusIdentification R A (aeval (torusThreaded R A (0, 1)) P) =
      aeval (threaded A detForm (0, 1)) P := by
    rw [← Polynomial.aeval_algHom_apply, torusIdentification_torusThreaded]
  have hS : torusIdentification R A (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R a)) =
      aeval (threaded A detForm (1, 0)) (Chebyshev.S R a) := by
    rw [← Polynomial.aeval_algHom_apply, torusIdentification_torusThreaded]
  rw [← hΦ, ← hΦ, map_mul, hP, hS, ← map_smul]
  exact congrArg Φ ((solidTorusClass_mul R A _ _).trans
    (hact P _ _ (meridian_smul_solidTorusClass_aeval_chebyshevS R A a)))

end Algebra

/-! ### The bands in the open solid torus -/

/-- The ring: the band of the open solid torus along the meridian circle of radius `1`, in the
plane of the circle. -/
def ringBand (q : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  Lens.shell (verticalBand (Torus.slopeParam 0 1) (fun _ => 0) (1 / 2) q)

/-- The strand: a band of the open solid torus parallel to the core, inside the ring. -/
def strandBand (q : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  Lens.shell (verticalBand (Torus.slopeParam 1 0) (fun _ => -2) 1 q)

/-- A vertical band of constant height over a curve of coprime slope of the torus is an embedded
annulus. -/
theorem isBandFamily_slopeBand {p q : ℤ} (h : IsCoprime p q) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (Torus.slopeParam p q) (fun _ => m) r :=
  isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => Torus.slopeParam p q) (m := fun _ => m)
    (r := fun _ => r) (fun _ => hr) (fun _ => Torus.contMDiff_slopeParam p q)
    (fun _ => Torus.periodic_slopeParam p q)
    (fun _ => Torus.mfderiv_slopeParam_ne_zero (by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [hcon.1, hcon.2] at h
      exact not_isCoprime_zero_zero h))
    (fun _ _ _ => (Torus.slopeParam_eq_iff h).1)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    fun _ _ => BoundarylessManifold.isInteriorPoint

/-- Threading a polynomial along a vertical band over a curve of coprime slope evaluates it at the
class of the curve, whatever the height and the width of the band. -/
theorem thread_slopeBand {R : Type*} [CommRing R] (A : Rˣ) {p q : ℤ} (h : IsCoprime p q) (m : ℝ)
    {r : ℝ} (hr : 0 < r) (P : R[X]) :
    threadFamily (thickenedOrientation Surface.torusOrientation) A (fun _ : Fin 1 => P)
        (fun _ => verticalBand (Torus.slopeParam p q) (fun _ => m) r) =
      aeval (torusThreaded R A (p, q)) P := by
  rw [thread_verticalBand_const Surface.torusOrientation A (Torus.contMDiff_slopeParam p q)
    (Torus.periodic_slopeParam p q) (fun t => Torus.mfderiv_slopeParam_ne_zero (by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [hcon.1, hcon.2] at h
      exact not_isCoprime_zero_zero h) t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun _ => BoundarylessManifold.isInteriorPoint) m hr, range_slopeParam_eq_torusCurve,
    torusThreaded_of_isCoprime R A h]

/-- In the thickened torus the ring lies above the strand. -/
theorem snd_strand_lt_snd_ring (i j : Fin 1) (s t s' t' : ℝ) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    ((fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => -2) 1) j (s', t')).2 <
      ((fun _ : Fin 1 => verticalBand (Torus.slopeParam 0 1) (fun _ => 0) (1 / 2)) i (s, t)).2 := by
  rw [abs_le] at ht ht'
  simp only [verticalBand_apply]
  linarith [ht.1, ht'.2]

/-- The ring and the strand are disjoint embedded annuli of the thickened torus. -/
theorem isBandFamily_ring_strand :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun _ : Fin 1 => verticalBand (Torus.slopeParam 0 1) (fun _ => 0) (1 / 2))
        fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => -2) 1) :=
  (isBandFamily_slopeBand isCoprime_one_right 0 (by norm_num)).append_of_above
    (isBandFamily_slopeBand isCoprime_one_left (-2) one_pos)
    fun i j s t s' t' ht ht' _ => snd_strand_lt_snd_ring i j s t s' t' ht ht'

/-- The ring and the strand are the images under the shell of bands of the thickened torus. -/
theorem ring_strand_eq :
    (![ringBand, strandBand] : Fin 2 → ℝ × ℝ → (Circle × ℝ) × ℝ) = fun i q => Lens.shell
      (Fin.append (fun _ : Fin 1 => verticalBand (Torus.slopeParam 0 1) (fun _ => 0) (1 / 2))
        (fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => -2) 1) i q) := by
  funext i q
  fin_cases i <;> rfl

/-- The ring and the strand are disjoint embedded annuli of the open solid torus. -/
theorem isBandFamily_ringBand_strandBand :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ![ringBand, strandBand] := by
  rw [ring_strand_eq]
  exact isBandFamily_ring_strand.comp_of_preserves Lens.contMDiff_shell Lens.injective_shell
    Lens.preserves_shell

variable {R : Type*} [CommRing R]

/-- **The ring in the open solid torus.**  A polynomial `P` on the ring around the strand threaded
by `S_a` multiplies the threading by the value of `P` at `-(A^(2a+2) + A^(-(2a+2)))`. -/
theorem thread_ringBand_strandBand (A : Rˣ) (P : R[X]) (a : ℕ) :
    threadFamily (thickenedOrientation annulusOrientation) A ![P, Chebyshev.S R a]
        ![ringBand, strandBand] =
      P.eval (-((A : R) ^ (2 * a + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * a + 2))) •
        threadFamily (thickenedOrientation annulusOrientation) A ![1, Chebyshev.S R a]
          ![ringBand, strandBand] := by
  have key : ∀ Q : R[X], threadFamily (thickenedOrientation annulusOrientation) A
      ![Q, Chebyshev.S R a] ![ringBand, strandBand] =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A Lens.shell
          (aeval (torusThreaded R A (0, 1)) Q *
            aeval (torusThreaded R A (1, 0)) (Chebyshev.S R a)) := fun Q => by
    have e : (![Q, Chebyshev.S R a] : Fin 2 → R[X]) =
        Fin.append (fun _ : Fin 1 => Q) fun _ : Fin 1 => Chebyshev.S R a := by
      funext i
      fin_cases i <;> rfl
    rw [ring_strand_eq, e, ← SkeinModule.map_thread_comp Lens.contMDiff_shell
      Lens.injective_shell Lens.preserves_shell _ isBandFamily_ring_strand,
      thread_append_of_above Surface.torusOrientation A
        (isBandFamily_slopeBand isCoprime_one_right 0 (by norm_num))
        (isBandFamily_slopeBand isCoprime_one_left (-2) one_pos)
        (fun i j s t s' t' ht ht' _ => snd_strand_lt_snd_ring i j s t s' t' ht ht'),
      thread_slopeBand A isCoprime_one_right 0 (by norm_num),
      thread_slopeBand A isCoprime_one_left (-2) one_pos]
  rw [key, key, map_shell_aeval_meridian_mul, map_one, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **A ring around a strand in a 3-manifold.**  Let `T` be an orientation-preserving chart of the
open solid torus in `M` and `b` a family of bands of `M` of which `i₁` is the image of the ring,
`i₂` the image of the strand, and the others lie outside the chart.  If `S_a` is threaded along the
band `i₂`, then `P` on the band `i₁` multiplies the threading by the value of `P` at
`-(A^(2a+2) + A^(-(2a+2)))`. -/
theorem thread_update_ringBand (o : Manifold.Orientation I M) (A : Rˣ)
    {T : (Circle × ℝ) × ℝ → M}
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) (hinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (h₁ : ∀ q, b i₁ q = T (ringBand q)) (h₂ : ∀ q, b i₂ q = T (strandBand q))
    (hdisj : ∀ i, i ≠ i₁ → i ≠ i₂ → Disjoint (range T) (band b i)) (Q : Fin n → R[X]) {a : ℕ}
    (hQ : Q i₂ = Chebyshev.S R a) (P : R[X]) :
    threadFamily o A (update Q i₁ P) b =
      P.eval (-((A : R) ^ (2 * a + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * a + 2))) •
        threadFamily o A (update Q i₁ 1) b := by
  obtain ⟨Λ, hΛ, -⟩ := KCF.exists_linearMap_thread_update (R := R) (A := A) hT hinj hTo hb hne
    hdisj Q
  have key : ∀ P' : R[X], threadFamily o A (update Q i₁ P') b =
      Λ (threadFamily (thickenedOrientation annulusOrientation) A ![P', Chebyshev.S R a]
        ![ringBand, strandBand]) := fun P' => by
    rw [hΛ ringBand strandBand P' _ isBandFamily_ringBand_strandBand]
    congr 1
    · rw [← hQ]
      funext i
      by_cases hi : i = i₂
      · subst hi
        simp [hne.symm]
      · simp [hi]
    · funext i
      by_cases hi : i = i₂
      · subst hi
        simpa using funext h₂
      · by_cases hi' : i = i₁
        · subst hi'
          simpa [hi] using funext h₁
        · simp [hi, hi']
  rw [key, key, thread_ringBand_strandBand, map_smul]

end FurtherNotions.PlumbingWRT
