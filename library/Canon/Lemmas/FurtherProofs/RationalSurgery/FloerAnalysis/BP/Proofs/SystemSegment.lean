/-
An embedded segment between two points of a surface off a system of circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ShadowSquash

/-!
# Segments off a system of circles

A surface of genus `n` cut along a system of `n` circles is the plane without finitely many
points.  A parabolic arc joins two of its points off the punctures, and a neighbourhood of the
arc is the image of a plane, squeezed.  So any two points off a system are the ends of the unit
segment of a parametrised plane which misses the circles.

## Main results

* `FloerAnalysis.BP.exists_segment_of_system`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open MOV _root_.FloerAnalysis.MOV

/-- The parabolic coordinates of the plane about the segment from `m - h` to `m + h`. -/
private def parabolic (m h : ℂ) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  m + ((v 0 : ℂ) + ((v 1 + c * (1 - v 0 ^ 2) : ℝ) : ℂ) * Complex.I) * h

/-- The inverse of the parabolic coordinates. -/
private def parabolicInv (m h : ℂ) (c : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((z - m) / h).re, ((z - m) / h).im - c * (1 - ((z - m) / h).re ^ 2)]

/-- The parabolic coordinates are a diffeomorphism of the plane onto the complex line. -/
private def parabolicDiffeo (m : ℂ) {h : ℂ} (hh : h ≠ 0) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun := parabolic m h c
  invFun := parabolicInv m h c
  left_inv v := by
    have e : (parabolic m h c v - m) / h =
        (v 0 : ℂ) + ((v 1 + c * (1 - v 0 ^ 2) : ℝ) : ℂ) * Complex.I := by
      simp [parabolic, hh]
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    ext i
    fin_cases i <;> simp [parabolicInv, hre, him]
  right_inv z := by
    simp only [parabolic, parabolicInv, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_add_cancel, Complex.re_add_im]
    field_simp
    ring
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_const.add (((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
      ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)).mul contDiff_const)
    exact (contDiff_piLp_apply 2).add
      (contDiff_const.mul (contDiff_const.sub ((contDiff_piLp_apply 2).pow 2)))
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    have hre : ContDiff ℝ ∞ fun z : ℂ => ((z - m) / h).re :=
      Complex.reCLM.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)
    have him : ContDiff ℝ ∞ fun z : ℂ => ((z - m) / h).im :=
      Complex.imCLM.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [parabolicInv]
    exacts [hre, him.sub (contDiff_const.mul (contDiff_const.sub (hre.pow 2)))]

/-- The diffeomorphism is given by the parabolic coordinates. -/
private theorem parabolicDiffeo_apply (m : ℂ) {h : ℂ} (hh : h ≠ 0) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : parabolicDiffeo m hh c v = parabolic m h c v :=
  rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {n : ℕ} {γ : Fin n → Circle → X}

/-- **Segments.**  Two points of a surface of genus `n` off a system of `n` circles are the ends
of the segment from `-1` to `1` of a parametrised plane off the circles. -/
theorem exists_segment_of_system {avoid : Set X} (hX : Surface.IsOfType X n 0 0) (hn : 0 < n)
    (hγ : IsSystem avoid γ) {a b : X} (ha : a ∉ ⋃ i, range (γ i)) (hb : b ∉ ⋃ i, range (γ i))
    (hab : a ≠ b) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) → X, IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ τ ∧ Injective τ ∧
      (∀ v, τ v ∉ ⋃ i, range (γ i)) ∧ τ !₂[-1, 0] = a ∧ τ !₂[1, 0] = b := by
  obtain ⟨e, -, -, hmodel⟩ := exists_planeModel hX hγ
  obtain ⟨E⟩ : Nonempty (Fin n × Bool ≃ Option (Fin (2 * n - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  obtain ⟨φ, χ, δ, hφ, hχ, hinv, hφA, hχA, -⟩ := hmodel E
  set P : Set ℂ := range fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ)
  set A : Set X := (⋃ i, range (γ i))ᶜ
  have hP : P.Finite := finite_range _
  have hA : IsOpen A := (isCompact_iUnion fun i =>
    isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous).isClosed.isOpen_compl
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ X ∞ :=
    { toFun := φ
      invFun := χ
      source := Pᶜ
      target := A
      map_source' := fun _ hz => hφA hz
      map_target' := fun _ hx => hχA hx
      left_inv' := fun _ hz => hinv.1 hz
      right_inv' := fun _ hx => hinv.2 hx
      open_source := hP.isClosed.isOpen_compl
      open_target := hA
      contMDiffOn_toFun := hφ
      contMDiffOn_invFun := hχ }
  set p := χ a
  set q := χ b
  have hh : (q - p) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 fun h => hab
    (by rw [← hinv.2 ha, ← hinv.2 hb]; exact congrArg φ h.symm)) two_ne_zero
  set h := (q - p) / 2
  set m := (q + p) / 2
  -- a parabola off the punctures
  obtain ⟨c, hc⟩ := (hP.image fun l => ((l - m) / h).im / (1 - ((l - m) / h).re ^ 2))
    |>.infinite_compl.nonempty
  set Ψ := parabolicDiffeo m hh c
  have hends : Ψ !₂[-1, 0] = p ∧ Ψ !₂[1, 0] = q := by
    constructor <;> simp [Ψ, parabolicDiffeo_apply, parabolic, m, h] <;> ring
  have hseg : ∀ x ∈ Icc (-1 : ℝ) 1, Ψ !₂[x, 0] ∈ Pᶜ := by
    intro x hx hm
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
    · rw [hends.1] at hm
      exact hχA ha hm
    · rw [hends.2] at hm
      exact hχA hb hm
    · refine hc ⟨_, hm, ?_⟩
      have hne : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx'.1, hx'.2]
      have e : (Ψ !₂[x, 0] - m) / h =
          (x : ℂ) + ((c * (1 - x ^ 2) : ℝ) : ℂ) * Complex.I := by
        simp [Ψ, parabolicDiffeo_apply, parabolic, hh]
      simp only [e, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring_nf
      field_simp
      ring
  obtain ⟨κ, ε, hε, hκ, hκi, hκV, hκid⟩ :=
    exists_shadowSquash (hP.isClosed.isOpen_compl.preimage Ψ.continuous) hseg
  have hmem : ∀ v, Ψ (κ v) ∈ Pᶜ := fun v => hκV (mem_range_self v)
  have hfix : ∀ x : ℝ, |x| ≤ 1 → κ !₂[x, 0] = !₂[x, 0] := fun x hx =>
    hκid _ (by simp; linarith) (by simpa using hε)
  refine ⟨φ ∘ Ψ ∘ κ, fun v => ?_, fun v w he => hκi (Ψ.injective ?_), fun v => hφA (hmem v),
    ?_, ?_⟩
  · have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (Ψ (κ v)) :=
      ⟨Φ, hmem v, fun _ _ => rfl⟩
    exact IsLocalDiffeomorphAt.comp (hg := h₁) (hf :=
      IsLocalDiffeomorphAt.comp (hg := Ψ.isLocalDiffeomorph (κ v)) (hf := hκ v))
  · exact (hinv.1 (hmem v)).symm.trans ((congrArg χ he).trans (hinv.1 (hmem w)))
  · simp only [comp_apply, hfix (-1) (by simp), hends.1]
    exact hinv.2 ha
  · simp only [comp_apply, hfix 1 (by simp), hends.2]
    exact hinv.2 hb

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
