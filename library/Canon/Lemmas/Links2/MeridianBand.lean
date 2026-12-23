/-
The annuli round the solid tori of a tube of a link.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Skein.FramedLink

/-!
# Annuli round the components of a link

On the boundary torus of a solid torus `T i` round a component of a link lies an annulus that runs
once round the component and is as wide as a short piece of it.

## Main definitions and results

* `Published2.MeridianBand.band T i`: this annulus, in the complement of the link.
* `Published2.MeridianBand.isBandFamily_strip`, `Published2.MeridianBand.isBandFamily_band`: such
  annuli for different components are disjoint embedded annuli.
* `Published2.MeridianBand.bandSet_band`, `Published2.MeridianBand.band_zero`: their points and
  their centre lines, the meridians.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MeridianBand

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- A point of a solid torus off its core is not on the link. -/
theorem tube_mem_complement (T : Knot.Tube L) (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    T i p ∈ L.complement :=
  (L.mem_complement _).2 fun j s h => hp (T.injective ((T.core j s).trans h)).2.1.symm

/-- A strip `σ` in `ℝ × ℂ` off the line `ℝ × {0}` that closes up to an annulus in `S¹ × ℂ` gives
disjoint embedded annuli round different components of a link. -/
theorem isBandFamily_strip (T : Knot.Tube L) {m : ℕ} {e : Fin m → Fin n}
    (he : Function.Injective e) {σ : ℝ × ℝ → ℝ × ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hd : ∀ p, Function.Injective (fderiv ℝ σ p)) (h0 : ∀ p, (σ p).2 ≠ 0)
    (hper : ∀ i s t, T i (σ (s + 1, t)) = T i (σ (s, t)))
    (hinj : ∀ s t s' t' : ℝ, |t - t'| ≤ 2 → (σ (s, t)).2 = (σ (s', t')).2 →
      (∃ j : ℤ, (σ (s, t)).1 - (σ (s', t')).1 = j * (2 * Real.pi)) → t = t' ∧ ∃ j : ℤ, s' = s + j) :
    Skein.IsBandFamily (𝓡 3) fun k p =>
      (⟨T (e k) (σ p), tube_mem_complement T _ (h0 p)⟩ : L.complement) := by
  have := L.isManifold
  have hσ' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ σ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hσ.contMDiff
  let b (k : Fin m) (p : ℝ × ℝ) : L.complement := ⟨T (e k) (σ p), tube_mem_complement T _ (h0 p)⟩
  have hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b k) := fun k =>
    Manifold.contMDiff_opens_iff.2 ((T.contMDiff (e k)).comp hσ')
  refine ⟨hs, fun k s t => Subtype.ext (hper _ s t), fun k s t _ => ?_,
    fun k l s t s' t' ht ht' h => ?_, fun k s t _ => BoundarylessManifold.isInteriorPoint⟩
  · have h4 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : L.complement → M) (b k (s, t)) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
    have h5 : (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : L.complement → M) (b k (s, t))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b k) (s, t)) =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (e k)) (σ (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) σ (s, t)) :=
      (mfderiv_comp _ h4 ((hs k).mdifferentiable (by simp) _)).symm.trans
        (mfderiv_comp _ ((T.contMDiff (e k)).mdifferentiable (by simp) _)
          (hσ'.mdifferentiable (by simp) _))
    have h6 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) σ (s, t)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact hd _
    intro v w hvw
    refine h6 (T.mfderiv_injective (e k) _ ?_)
    refine (congrArg (fun φ => φ v) h5).symm.trans (Eq.trans ?_ (congrArg (fun φ => φ w) h5))
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : L.complement → M) (b k (s, t))) hvw
  · obtain ⟨hkl, hw, hj⟩ := T.injective (congrArg Subtype.val h)
    exact ⟨he hkl, hinj s t s' t' ((abs_sub t t').trans (by linarith)) hw hj⟩

/-- The annulus round a solid torus: the first coordinate runs round the core and the second one
along it. -/
private def strip (p : ℝ × ℝ) : ℝ × ℂ :=
  (p.2, Complex.exp (p.1 * (2 * Real.pi * Complex.I)))

private theorem fderiv_strip_injective (p : ℝ × ℝ) : Function.Injective (fderiv ℝ strip p) := by
  have h1 := ((Complex.ofRealCLM.hasDerivAt (x := p.1)).mul_const (2 * Real.pi * Complex.I)).cexp
  have h2 : HasFDerivAt strip _ p :=
    hasFDerivAt_snd.prodMk (h1.hasFDerivAt.comp p hasFDerivAt_fst)
  rw [h2.fderiv]
  intro v w h
  have h3 := congrArg Prod.fst h
  have h4 := congrArg Prod.snd h
  simp at h3 h4
  exact Prod.ext h4 h3

/-- The annulus on the boundary torus of `T i` that runs round the `i`-th component. -/
def band (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℝ) : L.complement :=
  ⟨T i (strip p), tube_mem_complement T i (Complex.exp_ne_zero _)⟩

/-- The annuli round different components are disjoint embedded annuli. -/
theorem isBandFamily_band (T : Knot.Tube L) {m : ℕ} {e : Fin m → Fin n}
    (he : Function.Injective e) : Skein.IsBandFamily (𝓡 3) fun k => band T (e k) := by
  refine isBandFamily_strip T he (σ := strip)
    (contDiff_snd.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp)
    fderiv_strip_injective (fun _ => Complex.exp_ne_zero _)
    (fun i s t => congrArg (T i) (by simp [strip, add_mul, Complex.exp_add]))
    fun s t s' t' h1 hw hj => ⟨?_, ?_⟩
  · obtain ⟨j, hj : t - t' = j * (2 * Real.pi)⟩ := hj
    by_contra hne
    have h2 : j ≠ 0 := by
      rintro rfl
      exact hne (sub_eq_zero.1 (by simpa using hj))
    have h3 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    rw [hj, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    nlinarith [Real.two_le_pi]
  · obtain ⟨r, hr⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    have h1 : (s : ℂ) = s' + r := mul_right_cancel₀ Complex.two_pi_I_ne_zero (by rw [hr, add_mul])
    have h2 : s = s' + r := by exact_mod_cast h1
    exact ⟨-r, by push_cast; linarith⟩

/-- The points of the annuli. -/
theorem bandSet_band (T : Knot.Tube L) {m : ℕ} (e : Fin m → Fin n) :
    Skein.bandSet (fun k => band T (e k)) =
      {x : L.complement | ∃ k, ∃ (t : ℝ) (w : ℂ), |t| ≤ 1 ∧ ‖w‖ = 1 ∧ T (e k) (t, w) = x} := by
  ext x
  constructor
  · rintro ⟨k, r, t, ht, rfl⟩
    refine ⟨k, t, _, ht, ?_, rfl⟩
    rw [show (r : ℂ) * (2 * Real.pi * Complex.I) = ((r * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · rintro ⟨k, t, w, ht, hw, hx⟩
    refine ⟨k, Complex.arg w / (2 * Real.pi), t, ht, Subtype.ext (Eq.trans ?_ hx)⟩
    have h1 : Complex.exp ((Complex.arg w / (2 * Real.pi) : ℝ) * (2 * Real.pi * Complex.I)) = w := by
      have h2 := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at h2
      refine Eq.trans (congrArg Complex.exp ?_) h2
      have h3 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    exact congrArg (fun w => T (e k) (t, w)) h1

/-- The centre line of the annulus is the meridian. -/
theorem band_zero (T : Knot.Tube L) (i : Fin n) (r : ℝ) :
    (band T i (r, 0) : M) = T.meridian i 0 (r * (2 * Real.pi)) := by
  refine congrArg (fun z => T i (0, Complex.exp z)) ?_
  push_cast
  ring

/-- The only vectors that a tube in `ℝ³` carries to multiples of the velocity of a meridian are
those tangent to the unit circle. -/
theorem eq_smul_of_fderiv_tube_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Knot.Tube L) {i : Fin n} {θ c : ℝ} {v : ℝ × ℂ}
    (h : fderiv ℝ (T i) (0, Complex.exp (θ * Complex.I)) v = c • deriv (T.meridian i 0) θ) :
    v = c • (0, Complex.exp (θ * Complex.I) * Complex.I) := by
  have h1 : ContDiff ℝ ∞ (T i) := by
    have h := T.contMDiff i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  have h2 : Function.Injective (fderiv ℝ (T i) (0, Complex.exp (θ * Complex.I))) := by
    have h := T.mfderiv_injective i (0, Complex.exp (θ * Complex.I))
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h
  have h3 : HasDerivAt (fun s : ℝ => ((0 : ℝ), Complex.exp (s * Complex.I)))
      (0, Complex.exp (θ * Complex.I) * Complex.I) θ :=
    (hasDerivAt_const θ (0 : ℝ)).prodMk (Knot.Tube.hasDerivAt_cexp_mul_I θ)
  have h4 : deriv (T.meridian i 0) θ = _ :=
    ((h1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ h3).deriv
  rw [h4, ← map_smul] at h
  exact h2 h

end Published2.MeridianBand
