/-
Bands in an oriented three-manifold are turned about their cores.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.GermFamily
import Canon.Lemmas.Skein.CoreTube

/-!
# Turning bands about their cores

In an oriented three-manifold the normal planes along the core of a band are oriented, so the band
may be turned about its core.

## Main definitions

* `FurtherNotions.KirbyIsotopy.IsCoreChart I g Ψ`: coordinates of the normal planes along the cores of
  the band germs `g`.

## Main results

* `FurtherNotions.KirbyIsotopy.exists_isCoreChart`: such coordinates exist in an oriented
  three-manifold.
* `FurtherNotions.KirbyIsotopy.IsCoreChart.germIsotopic`: bands in the normal planes are isotopic when
  their directions are joined by directions.
* `FurtherNotions.KirbyIsotopy.germIsotopic_reflect`: a band is isotopic to the one with the transversal
  variable reversed.
-/

open Set Function Skein Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

variable (I) in
/-- The maps `Ψ i` of space are coordinates `(s, x, y)` near the cores of the band germs `g`: the
core of `g i` is the axis, and the band `g i` is the plane `y = 0`. -/
structure IsCoreChart (g : Fin n → ℝ × ℝ → M) (Ψ : Fin n → ℝ × ℝ × ℝ → M) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Ψ i)
  periodic : ∀ i s x y, Ψ i (s + 1, x, y) = Ψ i (s, x, y)
  apply_zero : ∀ i s x, Ψ i (s, x, 0) = g i (s, x)
  injective_mfderiv : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (Ψ i) (s, 0, 0))

/-- The band in the normal planes along a core with the direction `a s`. -/
def layBand (Ψ : Fin n → ℝ × ℝ × ℝ → M) (a : Fin n → ℝ → ℝ × ℝ) (i : Fin n) (q : ℝ × ℝ) : M :=
  Ψ i (q.1, q.2 • a i q.1)

namespace IsCoreChart

variable {g : Fin n → ℝ × ℝ → M} {Ψ : Fin n → ℝ × ℝ × ℝ → M}

/-- Bands in the normal planes along the cores of band germs are band germs, if their directions are
smooth, periodic and never zero. -/
theorem isBandGerm (h : IsCoreChart I g Ψ) (hg : IsBandGerm I g) {a : Fin n → ℝ → ℝ × ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hp : ∀ i s, a i (s + 1) = a i s) (h0 : ∀ i s, a i s ≠ 0) :
    IsBandGerm I (layBand Ψ a) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 • a i q.1) := fun i =>
    contDiff_fst.prodMk (contDiff_snd.smul ((ha i).comp contDiff_fst))
  have hcore : ∀ i s, layBand Ψ a i (s, 0) = g i (s, 0) := fun i s => by
    simp only [layBand, zero_smul]
    exact h.apply_zero i s 0
  refine ⟨fun i => (h.contMDiff i).comp (hc i).contMDiff, fun i s t => ?_, fun i s => ?_,
    fun i j s s' e => hg.2.2.2.1 i j s s' (by rw [← hcore, ← hcore, e]), fun i s => ?_⟩
  · simp only [layBand, hp]
    exact h.periodic i s _ _
  · have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 • a i q.1))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (a i s))) (s, 0) := by
      have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).smul
        ((((ha i).differentiable (by simp) s).hasFDerivAt).comp ((s, 0) : ℝ × ℝ)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))))
      refine (hasFDerivAt_fst.prodMk h1).congr_fderiv ?_
      ext <;> simp
    have hi : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (a i s))) := by
      intro v w hvw
      obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
      exact Prod.ext h1 (smul_left_injective ℝ (h0 i s) h2)
    have e0 : ((s, (0 : ℝ) • a i s) : ℝ × ℝ × ℝ) = (s, 0, 0) := by
      rw [zero_smul]
      rfl
    have hΨ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) I (Ψ i) (s, (0 : ℝ) • a i s)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (Ψ i) (s, (0 : ℝ) • a i s)) :=
      ((h.contMDiff i).mdifferentiable (by simp) _).hasMFDerivAt
    have h1 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) ((s, 0) : ℝ × ℝ) hΨ
      hd.hasMFDerivAt).mfderiv
    have h2 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (Ψ i) (s, (0 : ℝ) • a i s)) := by
      rw [e0]
      exact h.injective_mfderiv i s
    exact h1 ▸ h2.comp hi
  · rw [hcore]
    exact hg.2.2.2.2 i s

/-- Bands in the normal planes along the cores are isotopic when their directions are joined by
directions. -/
theorem germIsotopic (h : IsCoreChart I g Ψ) (hg : IsBandGerm I g) {A : ℝ → Fin n → ℝ → ℝ × ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 i q.2) (hp : ∀ u i s, A u i (s + 1) = A u i s)
    (h0 : ∀ u i s, A u i s ≠ 0) : GermIsotopic I (layBand Ψ (A 0)) (layBand Ψ (A 1)) := by
  refine ⟨fun u => layBand Ψ (A u), ⟨fun i => ?_, fun u _ => h.isBandGerm hg (fun i =>
    (hA i).comp (contDiff_const.prodMk contDiff_id)) (hp u) (h0 u)⟩, rfl, rfl⟩
  refine (h.contMDiff i).comp (ContDiff.contMDiff ?_)
  have h1 := hA i
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => A q.1 i q.2.1 :=
    h1.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).smul h2)

end IsCoreChart

/-- The linear coordinates of space. -/
def spaceOfCoords : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun p q => by
        ext j
        fin_cases j <;> simp
      map_smul' := fun c p => by
        ext j
        fin_cases j <;> simp }

/-- The point of space with three given coordinates. -/
theorem spaceOfCoords_apply (p : ℝ × ℝ × ℝ) : spaceOfCoords p = !₂[p.1, p.2.1, p.2.2] :=
  rfl

/-- A point of space determines its coordinates. -/
theorem injective_spaceOfCoords : Injective spaceOfCoords := by
  intro p q h
  rw [spaceOfCoords_apply, spaceOfCoords_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Coordinates of the normal planes along the cores of band germs in an oriented
three-manifold. -/
theorem exists_isCoreChart [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) :
    ∃ Ψ, IsCoreChart I g Ψ := by
  choose Ψ hΨ hp hb ho using fun i => CoreTube.exists_preservesAt_axis o hE (hg.1 i) (hg.2.1 i)
    (hg.2.2.1 i) (hg.2.2.2.2 i)
  refine ⟨fun i p => Ψ i (spaceOfCoords p), fun i => (hΨ i).comp spaceOfCoords.contMDiff,
    fun i s x y => ?_, fun i s x => hb i _ rfl, fun i s => ?_⟩
  · rw [← hp i (spaceOfCoords (s, x, y))]
    congr 1
    ext j
    fin_cases j <;> simp [spaceOfCoords_apply]
  · obtain ⟨A, hA, -⟩ := ho i s
    have e := mfderiv_comp (I' := 𝓡 3) ((s, 0, 0) : ℝ × ℝ × ℝ) (g := Ψ i) (f := spaceOfCoords)
      ((hΨ i).mdifferentiable (by simp) _) spaceOfCoords.differentiableAt.mdifferentiableAt
    have hi : Injective (mfderiv (𝓡 3) I (Ψ i) (spaceOfCoords (s, 0, 0))) := fun v w h =>
      A.injective ((hA v).trans (h.trans (hA w).symm))
    have hi' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) spaceOfCoords (s, 0, 0)) := by
      rw [mfderiv_eq_fderiv, spaceOfCoords.fderiv]
      exact injective_spaceOfCoords
    have h1 := hi.comp hi'
    rw [← ContinuousLinearMap.coe_comp, ← e] at h1
    exact h1

/-- **A band may be turned over**: it is isotopic to the band with the transversal variable
reversed. -/
theorem germIsotopic_reflect [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : GermIsotopic I g fun i q => g i (q.1, ε i * q.2) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isCoreChart o hE hg
  let A : ℝ → Fin n → ℝ → ℝ × ℝ := fun u i _ =>
    (Real.cos (u * (Real.pi * (1 - ε i) / 2)), Real.sin (u * (Real.pi * (1 - ε i) / 2)))
  have h := hΨ.germIsotopic hg (A := A) (fun i => by
    have : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * (Real.pi * (1 - ε i) / 2) := by fun_prop
    exact this.cos.prodMk this.sin) (fun _ _ _ => rfl) fun u i s h => by
      have h1 := Real.sin_sq_add_cos_sq (u * (Real.pi * (1 - ε i) / 2))
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at h1
      norm_num at h1
  convert h using 1
  · funext i q
    simp only [layBand, A, zero_mul, Real.cos_zero, Real.sin_zero, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero]
    exact (hΨ.apply_zero i _ _).symm
  · funext i q
    rw [← hΨ.apply_zero]
    rcases hε i with h1 | h1
    · simp [layBand, A, h1]
    · have h2 : Real.pi * (1 + 1) / 2 = Real.pi := by ring
      simp [layBand, A, h1, h2]

end FurtherNotions.KirbyIsotopy

end
