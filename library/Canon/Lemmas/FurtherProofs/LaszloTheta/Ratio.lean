/-
How the values of theta forms depend on the conditions.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Values

/-!
# Ratios of values of theta forms

When the covectors of the conditions vary, the value of the theta form at the orbit vector of a word
that glues a flat bundle varies like the determinant of the equations on the sections of the bundle,
divided by a factor that does not depend on the bundle.

## Main results

* `LaszloTheta.IsThetaForm.surjective_sectionEquations`.
* `LaszloTheta.IsThetaForm.apply_mul_det`.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FlatConnection LaszloLoops Module QuantumRep.SUn UpperHalfPlane

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n q r : ℕ} {x : Fin q → ℍ}
  {lam lam' : Fin q → Fin r → ℂ}

/-- **Matrices of functions with given values** combined by the covectors, with poles of order at
most `n`. -/
theorem exists_rightInverse_conditions (N : ℕ) (hsurj : Function.Surjective
      (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam)) :
    ∃ G : (Fin q → Fin N → ℂ) →ₗ[ℂ] regularPairs h n (Fin r × Fin N),
      conditions h N n x lam ∘ₗ G = 1 ∧ ∀ y, series h n _ (G y) ∈ regularSeries _ 0 := by
  set P : Submodule ℂ (regularPairs h n (Fin r × Fin N)) :=
    (regularSeries _ 0).comap (series h n _)
  have hT : Function.Surjective ((conditions h N n x lam).domRestrict P) := fun y => by
    choose u hu using fun j : Fin N => hsurj fun i _ => y i j
    choose c hc0 hf hc using fun j l => exists_expansion (u j l).2 n
    refine ⟨⟨⟨(fun a z => (u a.2 a.1).1 z 0, fun a => c a.2 a.1), fun a =>
      ⟨hf a.2 a.1, hc a.2 a.1⟩⟩, fun a k hk => hc0 a.2 a.1 k (by simpa using hk)⟩,
        funext fun i => funext fun j => ?_⟩
    have h1 := congrFun (congrFun (hu j) i) 0
    rw [sectionEquations_apply] at h1
    simpa [conditions] using h1
  obtain ⟨G, hG⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hT)
  exact ⟨P.subtype ∘ₗ G, hG, fun y => (G y).2⟩

/-- The values combined by other covectors depend linearly on those combined by independent ones,
for functions with poles of order at most `n`. -/
theorem exists_end_conditions (N : ℕ)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h)
    (hker : (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥)
    (hsurj : Function.Surjective
      (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam))
    (lam' : Fin q → Fin r → ℂ) :
    ∃ D : Module.End ℂ (Fin q → Fin N → ℂ), ∀ o, series h n _ o ∈ regularSeries _ 0 →
      D (conditions h N n x lam o) = conditions h N n x lam' o := by
  obtain ⟨G, hG, hG'⟩ := exists_rightInverse_conditions N hsurj
  refine ⟨conditions h N n x lam' ∘ₗ G, fun o ho => ?_⟩
  set o' := G (conditions h N n x lam o) - o
  have h1 : conditions h N n x lam o' = 0 :=
    (map_sub _ _ o).trans (sub_eq_zero.2 (LinearMap.congr_fun hG _))
  have h2 : series h n _ o' ∈ regularSeries _ 0 := by
    have h3 := sub_mem (hG' (conditions h N n x lam o)) ho
    rwa [← map_sub] at h3
  have h3 : conditions h N n x lam' o' = 0 := funext fun i => funext fun j =>
    show ∑ l, lam' i l * o'.1.1 (l, j) (x i) = 0 from
    Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ <|
      eq_zero_of_conditions hI hx hker (f := fun l => o'.1.1 (l, j)) (v := fun l => o'.1.2 (l, j))
        (fun l => o'.2 (l, j)) (fun l => h2 (l, j)) (fun i => congrFun (congrFun h1 i) j) l _ (hx i)
  exact sub_eq_zero.1 ((map_sub (conditions h N n x lam') _ o).symm.trans h3)

variable {hN : 2 ≤ N}
  {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
  {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)}

/-- The matrices of a gluing at points, as an automorphism of the vectors of values. -/
def pointwiseEquiv (A : Fin q → Matrix.SpecialLinearGroup (Fin N) ℂ) :
    (Fin q → Fin N → ℂ) ≃ₗ[ℂ] Fin q → Fin N → ℂ :=
  LinearEquiv.piCongrRight fun i => Matrix.SpecialLinearGroup.toLin' (A i)

/-- The equations on the sections of a glued bundle as conditions on matrices of functions. -/
theorem exists_pointwiseEquiv
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hw : IsGluingOf h R w) (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h) :
    ∃ e : (Fin q → Fin N → ℂ) ≃ₗ[ℂ] Fin q → Fin N → ℂ,
      ∀ o : regularPairs h n (Fin r × Fin N), series h n _ o ∈ wordLattice r w →
        ∃ u : Fin r → polarSections h R n, ∀ lam : Fin q → Fin r → ℂ,
          sectionEquations h R n x lam u = e (conditions h N n x lam o) := by
  obtain ⟨A, hdet, hA⟩ := exists_sections (n := n) (r := r) hI hw hx
  refine ⟨pointwiseEquiv fun i => ⟨A (x i), hdet _ (hx i)⟩, fun o ho => ?_⟩
  obtain ⟨u, -, hu⟩ := hA o ho
  exact ⟨u, hu⟩

/-- **The equations on the sections of a glued bundle take all values** if they are independent. -/
theorem IsThetaForm.surjective_sectionEquations (hΦ : IsThetaForm hN r Φ)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hw : IsGluingOf h R w) (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h)
    (hW : IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0))
    (hsurj : Function.Surjective
      (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam))
    (hker : (sectionEquations h R n x lam).ker = ⊥) :
    Function.Surjective (sectionEquations h R n x lam) := fun y => by
  obtain ⟨m, u, hF, hval⟩ := hΦ.exists_apply_eq h n x w
  obtain ⟨o, ho, ho', hval⟩ := hval lam hW
  obtain ⟨e, he⟩ := exists_pointwiseEquiv (n := n) (r := r) hI hw hx
  obtain ⟨G, hG, hG'⟩ := exists_rightInverse_conditions N hsurj
  obtain ⟨s, -, hs⟩ := hF.exists_add_mem (y := u - series h n _ ∘ₗ o) ho'
    (hval ▸ hΦ.apply_ne_zero hI hw hx hW hker)
  have h1 := hs _ (hG' (e.symm y))
  rw [LinearMap.sub_apply, sub_sub_cancel, LinearMap.comp_apply, ← map_add] at h1
  obtain ⟨v, hv⟩ := he _ h1
  refine ⟨v, (hv lam).trans ?_⟩
  rw [map_add, show conditions h N n x lam (o _) = 0 from LinearMap.congr_fun ho _,
    show conditions h N n x lam (G _) = _ from LinearMap.congr_fun hG _, add_zero]
  exact e.apply_symm_apply y

/-- **The ratio of the values of theta forms** of two systems of conditions. -/
theorem IsThetaForm.apply_mul_det (hΦ : IsThetaForm hN r Φ)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hw : IsGluingOf h R w) (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h)
    (hW : IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0))
    (hW' : IsCompl (conditionSpace h n x lam') (regularSeries (Fin r) 0))
    (hsurj' : Function.Surjective
      (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam'))
    (hker : (sectionEquations h R n x lam).ker = ⊥) {B D : Module.End ℂ (Fin q → Fin N → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    (hD : ∀ o, series h n _ o ∈ regularSeries _ 0 →
      D (conditions h N n x lam o) = conditions h N n x lam' o) :
    Φ (conditionSpace h n x lam') (loopOrbitVector hN r w) * LinearMap.det D =
      Φ (conditionSpace h n x lam) (loopOrbitVector hN r w) * LinearMap.det B := by
  obtain ⟨m, u, hF, hval⟩ := hΦ.exists_apply_eq h n x w
  obtain ⟨o, ho, ho', hval₀⟩ := hval lam hW
  obtain ⟨o₁, ho₁, ho₁', hval₁⟩ := hval lam' hW'
  obtain ⟨e, he⟩ := exists_pointwiseEquiv (n := n) (r := r) hI hw hx
  obtain ⟨G, hG, hG'⟩ := exists_rightInverse_conditions N hsurj'
  have hdet := hval₀ ▸ hΦ.apply_ne_zero hI hw hx hW hker
  have h1 : ∀ o o' : regularPairs h n (Fin r × Fin N),
      series h n _ o - series h n _ o' ∈ regularSeries _ 0 →
      conditions h N n x lam' o = conditions h N n x lam' o' → series h n _ o = series h n _ o' :=
    fun o o' ho ho0 => by
      rw [← map_sub] at ho
      have h3 := series_mem_columnsIn (x := x) (lam := lam') (o := o - o')
        ((map_sub _ o o').trans (sub_eq_zero.2 ho0))
      refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (funext fun a => ?_))
      exact congrFun (Submodule.disjoint_def.1 hW'.disjoint _ (h3 a.2) fun l => ho (l, a.2)) a.1
  have h2 : ∀ o : regularPairs h n (Fin r × Fin N), series h n _ o ∈ wordLattice r w →
      (e.symm.toLinearMap ∘ₗ B ∘ₗ e.toLinearMap) (conditions h N n x lam o) =
        conditions h N n x lam' o := fun o ho => by
    obtain ⟨v, hv⟩ := he o ho
    refine (LinearEquiv.symm_apply_eq e).2 ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hv, ← hv, ← hB]
    rfl
  have key := hF.det_mul_det ho ho₁ ho' ho₁' hdet hG hG' h1 h2 hD
  rw [hval₀, hval₁, key]
  exact congrArg _ (LinearMap.det_conj B e.symm)

end LaszloTheta
