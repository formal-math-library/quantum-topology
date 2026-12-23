/-
Knots that wind around an axis: tubes in a 3-manifold that maps to the punctured plane.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.AnnulusWinding
import Canon.Lemmas.Knot.ConcordanceExamples
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Surface.SimpleLoopTwoPoints
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Knots that wind around an axis

Let `M` be a 3-manifold with a continuous map `f : M → ℂ` that misses `0`, and let `K₀` be a knot
of `M` that `f` carries to the circle `t ↦ e^{it}`: the knot winds once around the axis `f = 0`.
The winding number around the axis gives two obstructions.

* A knot that is the image under a tube of a closed curve of the coordinates `ℝ × ℂ` is
  contractible in `M`, so it is not isotopic to `K₀` (`Knot.Tube.not_isotopic_of_winding`).
* No tube around a knot isotopic to `K₀` is zero-framed: the parallel of the tube is freely
  homotopic to `K₀`, so it winds once around the axis and is not null-homologous in the
  complement of the knot (`Knot.Tube.not_isZeroFramed_of_winding`).

The example is the open solid torus `Knot.SphereTube.solidTorus`, the 3-sphere without the great
circle `z₁ = 0`, with `f` the first complex coordinate.  Its core `Knot.SphereTube.solidTorusCore`
is the great circle `z₂ = 0`, and the standard tube of the great circle lies in it
(`Knot.SphereTube.solidTorusTube`).

The file also has `Knot.Tube.restrict`: a tube all of whose points lie in an open subset `U`, as a
tube in the manifold `U`.
-/

open scoped Manifold ContDiff unitInterval
open Metric

noncomputable section

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A tube of a link of `M` all of whose points lie in the open subset `U`, as a tube of the
restricted link in the manifold `U`. -/
def restrict (T : Tube L) (U : TopologicalSpace.Opens M) (hL : ∀ i t, L i t ∈ U)
    (hT : ∀ i p, T i p ∈ U) : Tube (L.restrict U hL) where
  toFun i p := ⟨T i p, hT i p⟩
  contMDiff' i :=
    (ContMDiff.subtypeVal_comp_iff U fun p => (⟨T i p, hT i p⟩ : U)).1 (T.contMDiff i)
  periodic' i t w := Subtype.ext (T.periodic i t w)
  mfderiv_injective' i p := by
    have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun p => (⟨T i p, hT i p⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U fun p => (⟨T i p, hT i p⟩ : U)).1 (T.contMDiff i)
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        (fun p => (⟨T i p, hT i p⟩ : U)) p := (hf.mdifferentiable (by simp)) p
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩ :=
      ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiable (by simp)) _
    have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        ((Subtype.val : U → M) ∘ fun p => (⟨T i p, hT i p⟩ : U)) p =
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => (⟨T i p, hT i p⟩ : U)) p) :=
      mfderiv_comp p h2 h1
    have h4 : ((Subtype.val : U → M) ∘ fun p => (⟨T i p, hT i p⟩ : U)) = T i := rfl
    rw [h4] at h3
    intro v w hvw
    apply T.mfderiv_injective i p
    rw [h3]
    show (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => (⟨T i p, hT i p⟩ : U)) p v) =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => (⟨T i p, hT i p⟩ : U)) p w)
    rw [hvw]
  injective' i j s t w w' h := T.injective (congrArg Subtype.val h)
  core' i t := Subtype.ext (T.core i t)

/-- The points of a restricted tube are those of the tube. -/
theorem restrict_apply (T : Tube L) (U : TopologicalSpace.Opens M) (hL : ∀ i t, L i t ∈ U)
    (hT : ∀ i p, T i p ∈ U) (i : Fin n) (p : ℝ × ℂ) :
    (T.restrict U hL hT i p : M) = T i p := rfl

/-- Let `f : M → ℂ` miss `0` and carry the knot `K₀` to the circle `t ↦ e^{it}`.  A knot that is
carried by a tube from a curve `γ` that closes up in the coordinates `ℝ × ℂ` is not isotopic to
`K₀`: the straight contraction of `γ` to a point contracts the knot inside the tube, and a
contractible closed curve does not wind around the axis `f = 0`. -/
theorem not_isotopic_of_winding (f : C(M, ℂ)) (hf : ∀ x, f x ≠ 0) {K₀ : Link (𝓡 3) M 1}
    (hK₀ : ∀ t : ℝ, f (K₀ 0 t) = Complex.exp (t * Complex.I)) {K : Link (𝓡 3) M 1} (T : Tube K)
    {γ : ℝ → ℝ × ℂ} (hγ : Continuous γ) (hper : ∀ t, γ (t + 2 * Real.pi) = γ t)
    {D : Link (𝓡 3) M 1} (hD : ∀ t, D 0 t = T 0 (γ t)) : ¬ K₀.IsotopicB D := by
  rintro ⟨F, hF, hF0, hF1⟩
  have hT : Continuous (T 0) := (T.contMDiff 0).continuous
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 0 p.2 := (hF 0).continuous
  set g₁ : ℝ × ℝ → ℂ := fun p => f (F (2 * p.1) 0 p.2) with hg₁
  set g₂ : ℝ × ℝ → ℂ :=
    fun p => f (T 0 ((2 - 2 * p.1) • γ p.2 + (2 * p.1 - 1) • γ 0)) with hg₂
  have hc₁ : Continuous g₁ :=
    f.continuous.comp (hFc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  have hc₂ : Continuous g₂ := by
    refine f.continuous.comp (hT.comp ?_)
    exact ((continuous_const.sub (continuous_const.mul continuous_fst)).smul
      (hγ.comp continuous_snd)).add
        (((continuous_const.mul continuous_fst).sub continuous_const).smul continuous_const)
  have h12 : ∀ p : ℝ × ℝ, p.1 = 1 / 2 → g₁ p = g₂ p := by
    intro p hp
    have e1 : (2 : ℝ) * p.1 = 1 := by rw [hp]; norm_num
    simp only [hg₁, hg₂, e1]
    rw [hF1, hD]
    congr 2
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, one_smul, zero_smul,
      add_zero]
  have h01 := Complex.eq_of_annulus_winding 1 0 1 (f (T 0 (γ 0)))
    (fun p => if p.1 ≤ 1 / 2 then g₁ p else g₂ p)
    (Continuous.if_le hc₁ hc₂ continuous_fst continuous_const h12)
    (fun p => by
      by_cases h : p.1 ≤ 1 / 2
      · simp only [h, if_true]
        exact hf _
      · simp only [h, if_false]
        exact hf _)
    (fun s t => by
      by_cases h : s ≤ 1 / 2
      · simp only [h, if_true, hg₁]
        rw [(F (2 * s)).periodic 0 t]
      · simp only [h, if_false, hg₂]
        rw [hper])
    (fun t => by
      have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [h, if_true, hg₁, mul_zero]
      rw [hF0, hK₀]
      push_cast
      ring_nf)
    (fun t => by
      have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [h, if_false, hg₂, mul_one]
      rw [show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, zero_smul,
        one_smul, zero_add]
      simp)
  exact absurd h01 one_ne_zero

/-- Let `f : M → ℂ` miss `0` and carry the knot `K₀` to the circle `t ↦ e^{it}`.  Then no tube
around a knot isotopic to `K₀` is zero-framed: the parallel of the tube is freely homotopic in
`M` to the knot and then to `K₀`, so it winds once around the axis `f = 0`, while the winding
number is a homomorphism on the fundamental group of the complement of the knot and vanishes on
null-homologous loops. -/
theorem not_isZeroFramed_of_winding (f : C(M, ℂ)) (hf : ∀ x, f x ≠ 0) {K₀ : Link (𝓡 3) M 1}
    (hK₀ : ∀ t : ℝ, f (K₀ 0 t) = Complex.exp (t * Complex.I)) {K : Link (𝓡 3) M 1}
    (hK : K₀.IsotopicB K) (T : Tube K) : ¬ T.IsZeroFramed := by
  intro hT
  obtain ⟨F, hF, hF0, hF1⟩ := hK
  -- the winding number around the axis, on the complement of the knot
  set ι : C(↥(Set.range (K 0))ᶜ, ℂ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩ with hι
  have hp : ∀ y, ι y ≠ 0 := fun y => hf y
  have h1 : Surface.SimpleLoop.windingHom ι 0 hp (T.framingBase 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) = 1 := by
    have h2 := congrArg
      (Abelianization.lift (Surface.SimpleLoop.windingHom ι 0 hp (T.framingBase 0))) (hT 0)
    rw [map_one] at h2
    exact h2
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap (T.parallelLoop 0)
  have hrep := FundamentalGroup.representsLoop_fromPath (T.parallelLoop 0) c hc
  rw [Surface.SimpleLoop.windingHom_eq_of_representsLoop ι 0 hp hrep] at h1
  have hdeg : Circle.degree ((Surface.Disc.directionFrom 0 ι hp).comp c) = 0 := by
    simpa using congrArg Multiplicative.toAdd h1
  -- the parallel is freely homotopic to the core of the tube, and the core to `K₀`
  have hTc : Continuous (T 0) := (T.contMDiff 0).continuous
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 0 p.2 := (hF 0).continuous
  set P₁ : I × I → M := fun q => F (2 * (q.1 : ℝ)) 0 (2 * Real.pi * (q.2 : ℝ)) with hP₁
  set P₂ : I × I → M :=
    fun q => T 0 (2 * Real.pi * (q.2 : ℝ), ((2 * (q.1 : ℝ) - 1 : ℝ) : ℂ)) with hP₂
  have hc₁ : Continuous P₁ := by
    refine hFc.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  have hc₂ : Continuous P₂ := by
    refine hTc.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_const.mul (continuous_subtype_val.comp continuous_snd)
    · exact Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)
  have h12 : ∀ q : I × I, (q.1 : ℝ) = 1 / 2 → P₁ q = P₂ q := by
    intro q hq
    have e1 : (2 : ℝ) * (q.1 : ℝ) = 1 := by rw [hq]; norm_num
    simp only [hP₁, hP₂, e1]
    rw [hF1, sub_self, Complex.ofReal_zero, T.core]
  have hPc : Continuous fun q : I × I => if (q.1 : ℝ) ≤ 1 / 2 then P₁ q else P₂ q :=
    Continuous.if_le hc₁ hc₂ (continuous_subtype_val.comp continuous_fst) continuous_const h12
  set G : C(I × I, Circle) := (Surface.Disc.directionFrom 0 f hf).comp ⟨_, hPc⟩ with hG
  have hhom : (ContinuousMap.id Circle).Homotopic
      ((Surface.Disc.directionFrom 0 ι hp).comp c) := by
    refine FundamentalGroup.homotopic_of_square G (fun s => ?_) (fun t => ?_) (fun t => ?_)
    · simp only [hG, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      congr 1
      by_cases h : (s : ℝ) ≤ 1 / 2
      · simp only [h, if_true, hP₁, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
        have := (F (2 * (s : ℝ))).periodic 0 0
        rw [zero_add] at this
        exact this.symm
      · simp only [h, if_false, hP₂, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
        have := T.periodic 0 0 ((2 * (s : ℝ) - 1 : ℝ) : ℂ)
        rw [zero_add] at this
        exact this.symm
    · have e : (if (((0 : I) : ℝ)) ≤ 1 / 2 then P₁ (0, t) else P₂ (0, t)) =
          K₀ 0 (2 * Real.pi * (t : ℝ)) := by
        rw [if_pos (by simp)]
        simp only [hP₁, Set.Icc.coe_zero, mul_zero]
        rw [hF0]
      simp only [hG, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply]
      rw [e]
      apply Circle.ext
      rw [Surface.Disc.coe_directionFrom, hK₀, sub_zero, Complex.norm_exp_ofReal_mul_I,
        Complex.ofReal_one, div_one, Circle.coe_exp]
    · have e : (if (((1 : I) : ℝ)) ≤ 1 / 2 then P₁ (1, t) else P₂ (1, t)) =
          T 0 (2 * Real.pi * (t : ℝ), 1) := by
        rw [if_neg (by simp; norm_num)]
        simp only [hP₂, Set.Icc.coe_one, mul_one]
        norm_num
      simp only [hG, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [e, hc t]
      rfl
  rw [← Circle.degree_eq_of_homotopic hhom, Circle.degree_id] at hdeg
  exact one_ne_zero hdeg

end Tube

namespace SphereTube

/-- The 3-sphere without the great circle `z₁ = 0`: an open solid torus whose core is the great
circle `z₂ = 0`. -/
def solidTorus : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  carrier := {x | zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0}
  is_open' := isOpen_ne_fun (differentiable_zCoord.continuous.comp continuous_subtype_val)
    continuous_const

/-- A point of the 3-sphere lies in the solid torus when its first complex coordinate is not
zero. -/
theorem mem_solidTorus {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ solidTorus ↔ zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := Iff.rfl

/-- The first complex coordinate, as a map from the solid torus to the punctured plane. -/
def solidTorusProj : C(solidTorus, ℂ) where
  toFun x := zCoord ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  continuous_toFun := differentiable_zCoord.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The first complex coordinate does not vanish on the solid torus. -/
theorem solidTorusProj_ne_zero (x : solidTorus) : solidTorusProj x ≠ 0 := x.2

/-- The points of the standard tube of the great circle lie in the solid torus. -/
theorem tube_mem_solidTorus (i : Fin 1) (p : ℝ × ℂ) : tube 0 i p ∈ solidTorus := by
  show zCoord (tubeFun 0 p) ≠ 0
  rw [zCoord_tubeFun]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 (rho_pos p)).ne') (Complex.exp_ne_zero _)

/-- The core of the solid torus: the great circle `t ↦ (e^{it}, 0)`, as a knot in the solid
torus. -/
def solidTorusCore : Link (𝓡 3) solidTorus 1 :=
  greatCircle.restrict solidTorus fun i t => tube_mem_solidTorus i (t, 0)

/-- The points of the core of the solid torus are those of the great circle. -/
theorem coe_solidTorusCore (i : Fin 1) (t : ℝ) :
    (solidTorusCore i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = greatCircle i t := rfl

/-- The first complex coordinate carries the core of the solid torus to the unit circle,
`t ↦ e^{it}`. -/
theorem solidTorusProj_core (t : ℝ) :
    solidTorusProj (solidTorusCore 0 t) = Complex.exp (t * Complex.I) := by
  show zCoord (tubeFun 0 (t, 0)) = _
  rw [zCoord_tubeFun]
  simp [rho]

/-- The standard tube of the great circle, as a tube around the core of the solid torus. -/
def solidTorusTube : Tube solidTorusCore :=
  (tube 0).restrict solidTorus (fun i t => tube_mem_solidTorus i (t, 0)) tube_mem_solidTorus

/-- The points of the tube around the core of the solid torus are those of the standard tube of
the great circle. -/
theorem coe_solidTorusTube (i : Fin 1) (p : ℝ × ℂ) :
    (solidTorusTube i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = tube 0 i p := rfl

/-- In the solid torus, a knot that is carried by a tube from a curve that closes up in the
coordinates `ℝ × ℂ` is not isotopic to the core. -/
theorem not_isotopic_solidTorusCore_of_eq {K : Link (𝓡 3) solidTorus 1} (T : Tube K)
    {γ : ℝ → ℝ × ℂ} (hγ : Continuous γ) (hper : ∀ t, γ (t + 2 * Real.pi) = γ t)
    {D : Link (𝓡 3) solidTorus 1} (hD : ∀ t, D 0 t = T 0 (γ t)) :
    ¬ solidTorusCore.IsotopicB D :=
  T.not_isotopic_of_winding solidTorusProj solidTorusProj_ne_zero solidTorusProj_core hγ hper hD

/-- In the solid torus, no tube around a knot isotopic to the core is zero-framed. -/
theorem not_isZeroFramed_of_isotopic_solidTorusCore {K : Link (𝓡 3) solidTorus 1}
    (hK : solidTorusCore.IsotopicB K) (T : Tube K) : ¬ T.IsZeroFramed :=
  T.not_isZeroFramed_of_winding solidTorusProj solidTorusProj_ne_zero solidTorusProj_core hK

end SphereTube

end Knot
