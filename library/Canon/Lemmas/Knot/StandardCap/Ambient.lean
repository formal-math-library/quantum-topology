/-
Isotopies of links in a normed space induced by families of maps of the ambient space.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Isotopies from families of ambient maps

A smooth family `Φ u` of maps of a normed space, each with a differentiable left inverse for `u`
in the unit interval and starting at the identity, carries every link to an isotopic link.  This
file proves that statement and applies it to translations, homotheties, and to two families of
linear maps of `ℝ³` that fix the first coordinate axis: shears along it and rotations about it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

section Ambient

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Let `Φ u` be a jointly smooth family of maps of a normed space with `Φ 0` the identity, and
suppose that for `u` in `[0, 1]` the map `Φ u` has a differentiable left inverse `Ψ u`.  Then the
image of a link under `Φ 1` is a link isotopic to it. -/
theorem exists_isotopic_of_ambient (L : Link 𝓘(ℝ, F) F n) (Φ Ψ : ℝ → F → F)
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hΨ : ∀ u ∈ Set.Icc (0 : ℝ) 1, Differentiable ℝ (Ψ u))
    (hinv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v, Ψ u (Φ u v) = v) (h0 : ∀ v, Φ 0 v = v) :
    ∃ L' : Link 𝓘(ℝ, F) F n, L.IsotopicB L' ∧ ∀ i t, L' i t = Φ 1 (L i t) := by
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 (L i p.2) := fun i =>
    hΦ.comp (contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd))
  have hcurve : ∀ u i, ContDiff ℝ ∞ fun t : ℝ => Φ u (L i t) := fun u i =>
    (hjoint i).comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ u i, Function.Periodic (fun t : ℝ => Φ u (L i t)) (2 * Real.pi) := fun u i t => by
    simp only [L.periodic i t]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (fun t : ℝ => Φ u (L i t)) t ≠ 0 := by
    intro u hu i t h
    have h1 : HasDerivAt (fun t : ℝ => Φ u (L i t)) 0 t := by
      rw [← h]
      exact ((hcurve u i).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Ψ u (Φ u (L i t))) (fderiv ℝ (Ψ u) (Φ u (L i t)) 0) t :=
      ((hΨ u hu) (Φ u (L i t))).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : (fun t : ℝ => Ψ u (Φ u (L i t))) = L i := funext fun s => hinv u hu _
    rw [h3, map_zero] at h2
    exact L.deriv_ne_zero i t h2.deriv
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Φ u (L i s) = Φ u (L j t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    apply L.injective
    rw [← hinv u hu (L i s), h, hinv u hu]
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  refine ⟨ofContDiff (fun i t => Φ 1 (L i t)) (hcurve 1) (hper 1) (hderiv 1 h1mem)
    (hinj 1 h1mem), ?_, fun i t => rfl⟩
  exact isotopic_of_curveFamily L _ (fun u i t => Φ u (L i t)) hjoint (fun u _ i => hper u i)
    hderiv hinj (fun i t => h0 _) (fun i t => rfl)

/-- A link is isotopic to each of its translates. -/
theorem exists_isotopic_translate (L : Link 𝓘(ℝ, F) F n) (p : F) :
    ∃ L' : Link 𝓘(ℝ, F) F n, L.IsotopicB L' ∧ ∀ i t, L' i t = L i t - p := by
  obtain ⟨L', hL', h⟩ := exists_isotopic_of_ambient L (fun u v => v - u • p) (fun u v => v + u • p)
    (by fun_prop) (fun u _ => by fun_prop) (fun u _ v => by simp) (fun v => by simp)
  exact ⟨L', hL', fun i t => by simp [h]⟩

/-- A link is isotopic to its image under each homothety of positive ratio. -/
theorem exists_isotopic_smul (L : Link 𝓘(ℝ, F) F n) {c : ℝ} (hc : 0 < c) :
    ∃ L' : Link 𝓘(ℝ, F) F n, L.IsotopicB L' ∧ ∀ i t, L' i t = c • L i t := by
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + u * (c - 1) := by
    intro u hu
    have h1 : 1 + u * (c - 1) = (1 - u) + u * c := by ring
    rw [h1]
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; norm_num
    · have := mul_pos h hc
      exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hu.2) this
  obtain ⟨L', hL', h⟩ := exists_isotopic_of_ambient L (fun u v => (1 + u * (c - 1)) • v)
    (fun u v => (1 + u * (c - 1))⁻¹ • v) (by fun_prop) (fun u _ => by fun_prop)
    (fun u hu v => by
      simp only [smul_smul]
      rw [inv_mul_cancel₀ (hpos u hu).ne', one_smul])
    (fun v => by simp)
  exact ⟨L', hL', fun i t => by simp [h]⟩

end Ambient

section Space

variable {n : ℕ}

/-- A map into `ℝ³` with smooth coordinates is smooth. -/
theorem contDiff_vec3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g h : G → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p => (!₂[f p, g p, h p] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- A map into `ℝ³` with differentiable coordinates is differentiable. -/
theorem differentiable_vec3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g h : G → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    Differentiable ℝ fun p => (!₂[f p, g p, h p] : EuclideanSpace ℝ (Fin 3)) := by
  rw [differentiable_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- The point of `ℝ³` with coordinates `(0, 0, 0)` is the origin. -/
theorem vec3_zero : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
  ext i
  fin_cases i <;> rfl

/-- A point of `ℝ³` is the point with its three coordinates. -/
theorem vec3_eta (v : EuclideanSpace ℝ (Fin 3)) :
    (!₂[v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)) = v := by
  ext i
  fin_cases i <;> rfl

/-- A link in `ℝ³` is isotopic to its image under the shear
`(x, y, z) ↦ (x + a y + b z, y, z)` along the first coordinate axis. -/
theorem exists_isotopic_shearX
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (a b : ℝ) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      ∀ i t, L' i t = !₂[L i t 0 + a * L i t 1 + b * L i t 2, L i t 1, L i t 2] := by
  obtain ⟨L', hL', h⟩ := exists_isotopic_of_ambient L
    (fun u v => !₂[v 0 + u * (a * v 1 + b * v 2), v 1, v 2])
    (fun u v => !₂[v 0 - u * (a * v 1 + b * v 2), v 1, v 2])
    (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ => differentiable_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ v => by
      ext i
      fin_cases i <;> simp)
    (fun v => by
      ext i
      fin_cases i <;> simp)
  refine ⟨L', hL', fun i t => ?_⟩
  rw [h]
  ext j
  fin_cases j <;> simp
  ring

/-- A link in `ℝ³` is isotopic to its image under the rotation by the angle `θ` about the first
coordinate axis, `(x, y, z) ↦ (x, y cos θ - z sin θ, y sin θ + z cos θ)`. -/
theorem exists_isotopic_rotX
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      ∀ i t, L' i t = !₂[L i t 0, Real.cos θ * L i t 1 - Real.sin θ * L i t 2,
        Real.sin θ * L i t 1 + Real.cos θ * L i t 2] := by
  obtain ⟨L', hL', h⟩ := exists_isotopic_of_ambient L
    (fun u v => !₂[v 0, Real.cos (u * θ) * v 1 - Real.sin (u * θ) * v 2,
      Real.sin (u * θ) * v 1 + Real.cos (u * θ) * v 2])
    (fun u v => !₂[v 0, Real.cos (u * θ) * v 1 + Real.sin (u * θ) * v 2,
      -(Real.sin (u * θ) * v 1) + Real.cos (u * θ) * v 2])
    (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ => differentiable_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ v => by
      have hcs := Real.cos_sq_add_sin_sq (u * θ)
      ext i
      fin_cases i
      · simp
      · simp
        linear_combination (v 1) * hcs
      · simp
        linear_combination (v 2) * hcs)
    (fun v => by
      ext i
      fin_cases i <;> simp)
  refine ⟨L', hL', fun i t => ?_⟩
  rw [h]
  simp

end Space

end Link

end Knot
