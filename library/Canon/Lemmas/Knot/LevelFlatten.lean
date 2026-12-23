/-
Flattening a surface of `ℝ³` near a level whose trace has been straightened.
-/
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.PlaneCircleComplement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Flattening a surface near a straightened level

The coordinates of `ℝ³` are `(x, y, z)`, and the plane coordinate of a level `x = const` is
`w = y + z i`.

* `Knot.exists_diffeomorph_of_planeFamily`: a smooth family of plane maps with a smooth family of
  inverses acts level by level as a diffeomorphism of `ℝ³`.
* `Knot.exists_diffeomorph_of_planeIsotopy_similarity`: the same for an isotopy of the plane
  followed, on each level, by the complex similarity that takes the images of two moving points
  to two prescribed points.
* `Knot.exists_diffeomorph_flat_of_level_isotopy`: if a curve is the unit circle of the plane
  `z = 0` in a slab around the level `x = a`, a surface is a product over its trace on that
  level (after a flow box), and an isotopy of the plane takes the trace to the chord of the unit
  disc, then a diffeomorphism of `ℝ³` that fixes the curve pointwise takes the surface to one
  that is the flat unit disc near the level.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- **A diffeomorphism of `ℝ³` from a family of plane maps.**  Let `h x` be a smooth family of
maps of the plane with a smooth family `h' x` of inverses.  Then some diffeomorphism of `ℝ³`
preserves the first coordinate `x` and acts on the plane coordinate `w = y + z i` of each level
by `h x`. -/
theorem exists_diffeomorph_of_planeFamily {h h' : ℝ → ℂ → ℂ}
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℂ => h q.1 q.2)
    (hh' : ContDiff ℝ ∞ fun q : ℝ × ℂ => h' q.1 q.2)
    (hl : ∀ x w, h' x (h x w) = w) (hr : ∀ x w, h x (h' x w) = w) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ p, Θ p 0 = p 0) ∧ ∀ p, (⟨Θ p 1, Θ p 2⟩ : ℂ) = h (p 0) ⟨p 1, p 2⟩ := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hpl : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (⟨p 1, p 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hcoord 1).prodMk (hcoord 2))
  let T : (ℝ → ℂ → ℂ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun g p =>
    !₂[p 0, (g (p 0) ⟨p 1, p 2⟩).re, (g (p 0) ⟨p 1, p 2⟩).im]
  have key : ∀ {g : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (fun q : ℝ × ℂ => g q.1 q.2) →
      ContDiff ℝ ∞ (T g) := by
    intro g hg
    have hg' : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => g (p 0) ⟨p 1, p 2⟩ :=
      hg.comp ((hcoord 0).prodMk hpl)
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hcoord 0
    · exact Complex.reCLM.contDiff.comp hg'
    · exact Complex.imCLM.contDiff.comp hg'
  have hinv : ∀ {g g' : ℝ → ℂ → ℂ}, (∀ x w, g' x (g x w) = w) → ∀ p, T g' (T g p) = p := by
    intro g g' hgg p
    ext i
    fin_cases i <;> simp [T, Complex.eta, hgg]
  refine ⟨⟨⟨T h, T h', hinv hl, hinv hr⟩, contMDiff_iff_contDiff.2 (key hh),
    contMDiff_iff_contDiff.2 (key hh')⟩, fun p => ?_, fun p => ?_⟩
  · show T h p 0 = p 0
    simp [T]
  · show (⟨T h p 1, T h p 2⟩ : ℂ) = h (p 0) ⟨p 1, p 2⟩
    simp [T, Complex.eta]

/-- **A level-preserving diffeomorphism from an isotopy of the plane, normalised by
similarities.**  Let `ψ u` be a smooth family of maps of the plane with a smooth family `χ u` of
inverses, `lam` a smooth function of the first coordinate `x`, and `m x ≠ n x`, `c x ≠ d x` smooth
families of points of the plane.  Then some diffeomorphism of `ℝ³` preserves `x` and acts on the
plane coordinate `w = y + z i` of each level by `ψ (lam x)` followed by the complex similarity
that takes the images of `m x` and `n x` to `c x` and `d x`. -/
theorem exists_diffeomorph_of_planeIsotopy_similarity {ψ χ : ℝ → ℂ → ℂ}
    (hψ : ContDiff ℝ ∞ fun q : ℝ × ℂ => ψ q.1 q.2)
    (hχ : ContDiff ℝ ∞ fun q : ℝ × ℂ => χ q.1 q.2)
    (hχψ : ∀ u z, χ u (ψ u z) = z) (hψχ : ∀ u z, ψ u (χ u z) = z)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) {m n c d : ℝ → ℂ}
    (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hmn : ∀ x, m x ≠ n x) (hcd : ∀ x, c x ≠ d x) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ p, Θ p 0 = p 0) ∧ ∀ p, (⟨Θ p 1, Θ p 2⟩ : ℂ) =
        c (p 0) + (ψ (lam (p 0)) ⟨p 1, p 2⟩ - ψ (lam (p 0)) (m (p 0))) *
          ((d (p 0) - c (p 0)) / (ψ (lam (p 0)) (n (p 0)) - ψ (lam (p 0)) (m (p 0)))) := by
  set u : ℝ → ℂ := fun x => ψ (lam x) (m x) with hu
  set v : ℝ → ℂ := fun x => ψ (lam x) (n x) with hv
  have hus : ContDiff ℝ ∞ u := hψ.comp (hlam.prodMk hm)
  have hvs : ContDiff ℝ ∞ v := hψ.comp (hlam.prodMk hn)
  have huv : ∀ x, v x - u x ≠ 0 := fun x h => hmn x (by
    have h1 := congrArg (χ (lam x)) (sub_eq_zero.1 h)
    simp only [hu, hv, hχψ] at h1
    exact h1.symm)
  have hdc : ∀ x, d x - c x ≠ 0 := fun x h => hcd x (sub_eq_zero.1 h).symm
  have hfst : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 := contDiff_fst
  have hsnd : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2 := contDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => ψ (lam q.1) q.2 :=
    hψ.comp ((hlam.comp hfst).prodMk hsnd)
  have h2 : ContDiff ℝ ∞ fun x => (v x - u x) / (d x - c x) := by
    simp only [div_eq_mul_inv]
    exact (hvs.sub hus).mul ((hd.sub hc).inv hdc)
  have h3 : ContDiff ℝ ∞ fun x => (d x - c x) / (v x - u x) := by
    simp only [div_eq_mul_inv]
    exact (hd.sub hc).mul ((hvs.sub hus).inv huv)
  have hl : ∀ x w, χ (lam x) (u x + (c x + (ψ (lam x) w - u x) * ((d x - c x) / (v x - u x)) -
      c x) * ((v x - u x) / (d x - c x))) = w := by
    intro x w
    have h4 : (c x + (ψ (lam x) w - u x) * ((d x - c x) / (v x - u x)) - c x) *
        ((v x - u x) / (d x - c x)) = ψ (lam x) w - u x := by
      have := huv x
      have := hdc x
      field_simp
      ring
    rw [h4, add_sub_cancel, hχψ]
  have hr : ∀ x w, c x + (ψ (lam x) (χ (lam x) (u x + (w - c x) * ((v x - u x) / (d x - c x)))) -
      u x) * ((d x - c x) / (v x - u x)) = w := by
    intro x w
    have h4 : (u x + (w - c x) * ((v x - u x) / (d x - c x)) - u x) *
        ((d x - c x) / (v x - u x)) = w - c x := by
      have := huv x
      have := hdc x
      field_simp
      ring
    rw [hψχ, h4, add_sub_cancel]
  exact exists_diffeomorph_of_planeFamily
    (h := fun x w => c x + (ψ (lam x) w - u x) * ((d x - c x) / (v x - u x)))
    (h' := fun x w => χ (lam x) (u x + (w - c x) * ((v x - u x) / (d x - c x))))
    ((hc.comp hfst).add ((h1.sub (hus.comp hfst)).mul (h3.comp hfst)))
    (hχ.comp ((hlam.comp hfst).prodMk
      ((hus.comp hfst).add ((hsnd.sub (hc.comp hfst)).mul (h2.comp hfst))))) hl hr

/-- A smooth positive function `s` on the line with `x² + s(x)² = 1` on a closed interval
inside `(-1, 1)`. -/
theorem exists_contDiff_pos_sq_add_sq_eq_one {a η : ℝ} (hη : 0 < η) (haη : |a| + η < 1) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ x, 0 < s x) ∧ ∀ x, |x - a| ≤ η → x ^ 2 + s x ^ 2 = 1 := by
  let b : ContDiffBump a := ⟨η, (η + (1 - |a|)) / 2, hη, by linarith⟩
  have hpos : ∀ x, 0 < 1 - b x * x ^ 2 := by
    intro x
    by_cases hx : dist x a < (η + (1 - |a|)) / 2
    · have h1 : |x| < 1 := by
        have h2 : |x - a| < (η + (1 - |a|)) / 2 := by rwa [Real.dist_eq] at hx
        calc |x| = |(x - a) + a| := by ring_nf
          _ ≤ |x - a| + |a| := abs_add_le _ _
          _ < 1 := by linarith
      have h3 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 h1
      nlinarith [mul_le_mul_of_nonneg_right (b.le_one (x := x)) (sq_nonneg x)]
    · rw [b.zero_of_le_dist (not_lt.1 hx)]
      norm_num
  refine ⟨fun x => Real.sqrt (1 - b x * x ^ 2),
    (contDiff_const.sub (b.contDiff.mul (contDiff_id.pow 2))).sqrt fun x => (hpos x).ne',
    fun x => Real.sqrt_pos.2 (hpos x), fun x hx => ?_⟩
  have h1 : b x = 1 := b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
  rw [Real.sq_sqrt (hpos x).le, h1]
  ring

/-- **Flattening a surface along a straightened level.**  Let `C` agree with the unit circle of
the plane `z = 0` in the slab `|x - a| < η`, which lies inside `|x| < 1`.  Let `Φ` be a flow box
of the pair `(F, C)` at the level `x = a`: a diffeomorphism of `ℝ³` that preserves `x`, is the
identity on the plane `x = a` and outside the slab, and makes `F` and `C` products over their
traces on the plane `x = a` in the thinner slab `|x - a| < ε`.  Let `ψ u` be a smooth family of
maps of the plane with a smooth family `χ u` of inverses, starting at the identity, such that
`ψ 1` carries the trace of `F` on the plane `x = a` (in the coordinate `w = y + z i`) onto the
chord of the unit disc at that level and fixes the two ends of the chord.  Then some
diffeomorphism `G` of `ℝ³` preserves `x`, is the identity outside the slab, fixes every point of
`C`, and carries `F` to a set that is the flat unit disc in a slab `|x - a| < δ`. -/
theorem exists_diffeomorph_flat_of_level_isotopy
    {F C : Set (EuclideanSpace ℝ (Fin 3))} {a η ε : ℝ} (haη : |a| + η < 1)
    (hC : C ∩ {p | |p 0 - a| < η} = planeCircle ∩ {p | |p 0 - a| < η})
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hε : 0 < ε) (hεη : ε < η) (hΦ0 : ∀ p, Φ p 0 = p 0) (hΦa : ∀ p, p 0 = a → Φ p = p)
    (hΦη : ∀ p, η ≤ |p 0 - a| → Φ p = p)
    (hΦF : Φ '' F ∩ {p | |p 0 - a| < ε} = {p | |p 0 - a| < ε ∧ !₂[a, p 1, p 2] ∈ F})
    (hΦC : Φ '' C ∩ {p | |p 0 - a| < ε} = {p | |p 0 - a| < ε ∧ !₂[a, p 1, p 2] ∈ C})
    (ψ χ : ℝ → ℂ → ℂ) (hψ : ContDiff ℝ ∞ fun q : ℝ × ℂ => ψ q.1 q.2)
    (hχ : ContDiff ℝ ∞ fun q : ℝ × ℂ => χ q.1 q.2)
    (hχψ : ∀ u z, χ u (ψ u z) = z) (hψχ : ∀ u z, ψ u (χ u z) = z) (hψ0 : ∀ z, ψ 0 z = z)
    (hψA : ψ 1 '' {w : ℂ | (!₂[a, w.re, w.im] : EuclideanSpace ℝ (Fin 3)) ∈ F} =
      segment ℝ (-(Real.sqrt (1 - a ^ 2) : ℂ)) (Real.sqrt (1 - a ^ 2) : ℂ))
    (hψm : ψ 1 (-(Real.sqrt (1 - a ^ 2) : ℂ)) = -(Real.sqrt (1 - a ^ 2) : ℂ))
    (hψp : ψ 1 (Real.sqrt (1 - a ^ 2) : ℂ) = (Real.sqrt (1 - a ^ 2) : ℂ)) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      0 < δ ∧ δ < ε ∧ (∀ p, G p 0 = p 0) ∧ (∀ p, η ≤ |p 0 - a| → G p = p) ∧ (∀ p ∈ C, G p = p) ∧
      G '' F ∩ {p | |p 0 - a| < δ} = planeDisc ∩ {p | |p 0 - a| < δ} := by
  have hη : 0 < η := hε.trans hεη
  obtain ⟨s, hs, hspos, hsq⟩ := exists_contDiff_pos_sq_add_sq_eq_one hη haη
  have haa : |a - a| ≤ η := by simpa using hη.le
  set σ : ℝ := Real.sqrt (1 - a ^ 2) with hσ
  have hsa : s a = σ := by
    rw [hσ, ← Real.sqrt_sq (hspos a).le]
    congr 1
    linarith [hsq a haa]
  have hσ0 : 0 < σ := hsa ▸ hspos a
  have hσsq : a ^ 2 + σ ^ 2 = 1 := hsa ▸ hsq a haa
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ0.ne'
  -- the cut-off
  let b : ContDiffBump a := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hb1 : ∀ x, |x - a| ≤ ε / 2 → b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
  have hb0 : ∀ x, ε ≤ |x - a| → b x = 0 := fun x hx =>
    b.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  -- the two points of the circle on the level `x`, straightened by `Φ`
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  set Q : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun τ x => !₂[x, τ * s x, 0] with hQ
  have hQs : ∀ τ, ContDiff ℝ ∞ (Q τ) := by
    intro τ
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const.mul hs
    · exact contDiff_const
  have hΦs : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  set m : ℝ → ℝ → ℂ := fun τ x => ⟨Φ (Q τ x) 1, Φ (Q τ x) 2⟩ with hm
  have hms : ∀ τ, ContDiff ℝ ∞ (m τ) := fun τ =>
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((((hcoord 1).comp hΦs).comp (hQs τ)).prodMk (((hcoord 2).comp hΦs).comp (hQs τ)))
  have hmne : ∀ x, m (-1) x ≠ m 1 x := by
    intro x h
    have h1 : Φ (Q (-1) x) = Φ (Q 1 x) := by
      ext i
      fin_cases i
      · simp [hΦ0, hQ]
      · exact congrArg Complex.re h
      · exact congrArg Complex.im h
    have h2 : Q (-1) x 1 = Q 1 x 1 := by rw [Φ.injective h1]
    simp only [hQ] at h2
    simp at h2
    linarith [hspos x]
  have hmfix : ∀ τ x, Φ (Q τ x) = Q τ x → m τ x = ((τ * s x : ℝ) : ℂ) := by
    intro τ x h
    have h1 : m τ x = ⟨Q τ x 1, Q τ x 2⟩ := by simp only [hm, h]
    rw [h1]
    apply Complex.ext <;> simp [hQ]
  have hmout : ∀ τ x, η ≤ |x - a| → m τ x = ((τ * s x : ℝ) : ℂ) := fun τ x hx =>
    hmfix τ x (hΦη _ (by simpa [hQ] using hx))
  have hma : ∀ τ, m τ a = ((τ * σ : ℝ) : ℂ) := fun τ => by
    rw [← hsa]
    exact hmfix τ a (hΦa _ (by simp [hQ]))
  have hmin : ∀ τ : ℝ, τ ^ 2 = 1 → ∀ x, |x - a| < ε → m τ x = ((τ * σ : ℝ) : ℂ) := by
    intro τ hτ
    have hcirc : ∀ x, |x - a| < ε → (m τ x).im = 0 ∧ (m τ x).re ^ 2 = σ ^ 2 := by
      intro x hx
      have hxη : |x - a| < η := hx.trans hεη
      have hQC : Q τ x ∈ C := by
        have h1 : Q τ x ∈ planeCircle ∩ {p | |p 0 - a| < η} := by
          refine ⟨⟨?_, by simp [hQ]⟩, by simpa [hQ] using hxη⟩
          have h2 := hsq x hxη.le
          simp only [hQ]
          simp
          nlinarith [h2, hτ]
        rw [← hC] at h1
        exact h1.1
      have h1 : Φ (Q τ x) ∈ Φ '' C ∩ {p | |p 0 - a| < ε} :=
        ⟨mem_image_of_mem _ hQC, by simpa [hΦ0, hQ] using hx⟩
      rw [hΦC] at h1
      have h2 : (!₂[a, Φ (Q τ x) 1, Φ (Q τ x) 2] : EuclideanSpace ℝ (Fin 3)) ∈
          planeCircle ∩ {p | |p 0 - a| < η} := by
        rw [← hC]
        exact ⟨h1.2, by simpa using hη⟩
      obtain ⟨⟨h3, h4⟩, -⟩ := h2
      simp at h3 h4
      exact ⟨h4, by simp only [hm]; linarith [hσsq]⟩
    intro x hx
    have hcont : Continuous fun y => (m τ y).re :=
      Complex.continuous_re.comp (hms τ).continuous
    have hre : (m τ x).re = τ * σ := by
      by_contra hne
      have h5 : (m τ x).re = -(τ * σ) := by
        have h7 : (m τ x).re ^ 2 = (τ * σ) ^ 2 := by rw [(hcirc x hx).2, mul_pow, hτ, one_mul]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h | h
        · exact absurd h hne
        · exact h
      have h8 : (0 : ℝ) ∈ uIcc ((m τ a).re) ((m τ x).re) := by
        rw [hma, h5, Complex.ofReal_re, mem_uIcc]
        rcases le_total 0 (τ * σ) with h | h
        · right
          constructor <;> linarith
        · left
          constructor <;> linarith
      obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hcont.continuousOn h8
      have hyε : |y - a| < ε := lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hy) hx
      have h9 := (hcirc y hyε).2
      simp only at hy0
      rw [hy0] at h9
      nlinarith [hσ0]
    exact Complex.ext (by simpa using hre) (by simpa using (hcirc x hx).1)
  have hV : ∀ x, ψ (b x) (m 1 x) - ψ (b x) (m (-1) x) ≠ 0 := fun x h => hmne x (by
    have h1 := congrArg (χ (b x)) (sub_eq_zero.1 h)
    simp only [hχψ] at h1
    exact h1.symm)
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_diffeomorph_of_planeIsotopy_similarity hψ hχ hχψ hψχ b.contDiff
    (hms (-1)) (hms 1) (c := fun x => ((-s x : ℝ) : ℂ)) (d := fun x => ((s x : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp hs.neg) (Complex.ofRealCLM.contDiff.comp hs) hmne
    (fun x h => by
      have h1 := Complex.ofReal_injective h
      linarith [hspos x])
  have hG : ∀ p, (⟨Θ (Φ p) 1, Θ (Φ p) 2⟩ : ℂ) = ((-s (p 0) : ℝ) : ℂ) +
      (ψ (b (p 0)) ⟨Φ p 1, Φ p 2⟩ - ψ (b (p 0)) (m (-1) (p 0))) *
        ((((s (p 0) : ℝ) : ℂ) - ((-s (p 0) : ℝ) : ℂ)) /
          (ψ (b (p 0)) (m 1 (p 0)) - ψ (b (p 0)) (m (-1) (p 0)))) := fun p => by
    rw [hΘ, hΦ0]
  have hext : ∀ p q : EuclideanSpace ℝ (Fin 3), q 0 = p 0 → (⟨q 1, q 2⟩ : ℂ) = ⟨p 1, p 2⟩ →
      q = p := by
    intro p q h0 h
    ext i
    fin_cases i
    · exact h0
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hsC : ∀ x, ((s x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hspos x).ne'
  -- outside the slab
  have hout : ∀ p : EuclideanSpace ℝ (Fin 3), η ≤ |p 0 - a| → Θ (Φ p) = p := by
    intro p hp
    refine hext p _ (by rw [hΘ0, hΦ0]) ?_
    rw [hG, hΦη p hp, hb0 _ (hεη.le.trans hp), hψ0, hψ0, hψ0, hmout _ _ hp, hmout _ _ hp]
    have := hsC (p 0)
    push_cast
    field_simp
    ring
  -- the points of the curve
  have hfixQ : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ x, Θ (Φ (Q τ x)) = Q τ x := by
    intro τ hτ x
    have hx : Q τ x 0 = x := by simp [hQ]
    refine hext _ _ (by rw [hΘ0, hΦ0]) ?_
    rw [hG, hx]
    have h1 : (⟨Φ (Q τ x) 1, Φ (Q τ x) 2⟩ : ℂ) = m τ x := rfl
    have h2 : (⟨Q τ x 1, Q τ x 2⟩ : ℂ) = ((τ * s x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hQ]
    rw [h1, h2]
    rcases hτ with rfl | rfl
    · rw [mul_div_assoc', mul_div_cancel_left₀ _ (hV x), add_sub_cancel, one_mul]
    · rw [sub_self, zero_mul, add_zero, neg_one_mul]
  refine ⟨Φ.trans Θ, ε / 2, by positivity, by linarith, fun p => ?_, hout, fun p hp => ?_, ?_⟩
  · show Θ (Φ p) 0 = p 0
    rw [hΘ0, hΦ0]
  · show Θ (Φ p) = p
    rcases le_or_gt η (|p 0 - a|) with hpη | hpη
    · exact hout p hpη
    · have h1 : p ∈ planeCircle ∩ {p | |p 0 - a| < η} := by
        rw [← hC]
        exact ⟨hp, hpη⟩
      obtain ⟨⟨h2, h3⟩, -⟩ := h1
      have h4 : p 1 ^ 2 = s (p 0) ^ 2 := by linarith [hsq (p 0) hpη.le]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
      · have h5 : p = Q 1 (p 0) := by
          ext i
          fin_cases i <;> simp [hQ, h, h3]
        rw [h5]
        exact hfixQ 1 (Or.inl rfl) _
      · have h5 : p = Q (-1) (p 0) := by
          ext i
          fin_cases i <;> simp [hQ, h, h3]
        rw [h5]
        exact hfixQ (-1) (Or.inr rfl) _
  · -- flatness
    have hseg : segment ℝ (-(σ : ℂ)) (σ : ℂ) = (fun r : ℝ => (r : ℂ)) '' Icc (-σ) σ := by
      rw [← segment_eq_Icc (by linarith : -σ ≤ σ)]
      have := image_segment ℝ Complex.ofRealCLM.toAffineMap (-σ) σ
      simpa using this.symm
    have hkey : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε / 2 →
        (⟨Θ (Φ p) 1, Θ (Φ p) 2⟩ : ℂ) = ψ 1 ⟨Φ p 1, Φ p 2⟩ * (((s (p 0) : ℝ) : ℂ) / (σ : ℂ)) := by
      intro p hp
      have hpε : |p 0 - a| < ε := by linarith
      rw [hG, hb1 _ hp.le, hmin (-1) (by norm_num) _ hpε, hmin 1 (by norm_num) _ hpε]
      have e1 : ((-1 * σ : ℝ) : ℂ) = -(σ : ℂ) := by push_cast; ring
      have e2 : ((1 * σ : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
      rw [e1, e2, hψm, hψp]
      have := hsC (p 0)
      push_cast
      field_simp
      ring
    ext q
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_planeDisc]
    constructor
    · rintro ⟨⟨p, hpF, rfl⟩, hq⟩
      have hq0 : (Φ.trans Θ) p 0 = p 0 := by
        show Θ (Φ p) 0 = p 0
        rw [hΘ0, hΦ0]
      have hq' := hq
      rw [hq0] at hq
      have hpε : |p 0 - a| < ε := by linarith
      have h1 : Φ p ∈ Φ '' F ∩ {p | |p 0 - a| < ε} :=
        ⟨mem_image_of_mem _ hpF, by simpa [hΦ0] using hpε⟩
      rw [hΦF] at h1
      have h2 : ψ 1 ⟨Φ p 1, Φ p 2⟩ ∈ segment ℝ (-(σ : ℂ)) (σ : ℂ) := by
        rw [← hψA]
        exact mem_image_of_mem _ h1.2
      rw [hseg] at h2
      obtain ⟨r, hr, hr'⟩ := h2
      have h3 := hkey p hq
      rw [← hr'] at h3
      have h4 : (Φ.trans Θ) p 1 = r * (s (p 0) / σ) := by
        have := congrArg Complex.re h3
        simpa [← Complex.ofReal_div, ← Complex.ofReal_mul] using this
      have h5 : (Φ.trans Θ) p 2 = 0 := by
        have := congrArg Complex.im h3
        simpa [← Complex.ofReal_div, ← Complex.ofReal_mul] using this
      refine ⟨⟨h5, ?_⟩, hq'⟩
      rw [hq0, h4]
      have h6 := hsq (p 0) (by linarith)
      have h7 : (r / σ) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        nlinarith [hr.1, hr.2]
      have h8 : (r * (s (p 0) / σ)) ^ 2 = (r / σ) ^ 2 * s (p 0) ^ 2 := by ring
      rw [h8]
      nlinarith [sq_nonneg (s (p 0))]
    · rintro ⟨⟨hq2, hq1⟩, hq⟩
      have hqε : |q 0 - a| < ε := by linarith
      have h6 := hsq (q 0) (by linarith)
      have hs0 := hspos (q 0)
      have h7 : |q 1| ≤ s (q 0) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have hr : q 1 * σ / s (q 0) ∈ Icc (-σ) σ := by
        have h8 := abs_le.1 h7
        constructor
        · rw [le_div_iff₀ hs0]
          nlinarith [h8.1]
        · rw [div_le_iff₀ hs0]
          nlinarith [h8.2]
      have h9 : ((q 1 * σ / s (q 0) : ℝ) : ℂ) ∈ segment ℝ (-(σ : ℂ)) (σ : ℂ) := by
        rw [hseg]
        exact mem_image_of_mem _ hr
      rw [← hψA] at h9
      obtain ⟨W, hW, hW'⟩ := h9
      have h10 : (!₂[q 0, W.re, W.im] : EuclideanSpace ℝ (Fin 3)) ∈
          Φ '' F ∩ {p | |p 0 - a| < ε} := by
        rw [hΦF]
        exact ⟨by simpa using hqε, by simpa using hW⟩
      obtain ⟨⟨p, hpF, hp⟩, -⟩ := h10
      have hp0 : p 0 = q 0 := by
        rw [← hΦ0, hp]
        simp
      refine ⟨⟨p, hpF, hext q _ ?_ ?_⟩, hq⟩
      · show Θ (Φ p) 0 = q 0
        rw [hΘ0, hΦ0, hp0]
      · show (⟨Θ (Φ p) 1, Θ (Φ p) 2⟩ : ℂ) = ⟨q 1, q 2⟩
        rw [hkey p (by rw [hp0]; exact hq), hp, hp0]
        have h11 : (⟨(!₂[q 0, W.re, W.im] : EuclideanSpace ℝ (Fin 3)) 1,
            (!₂[q 0, W.re, W.im] : EuclideanSpace ℝ (Fin 3)) 2⟩ : ℂ) = W := by
          apply Complex.ext <;> simp
        rw [h11, hW', hq2]
        have := hsC (q 0)
        apply Complex.ext
        · simp [← Complex.ofReal_div, ← Complex.ofReal_mul]
          field_simp
        · simp [← Complex.ofReal_div, ← Complex.ofReal_mul]

end Knot
