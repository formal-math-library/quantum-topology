/-
The values of theta forms at the orbit vectors of gluings.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.FrameDeterminant
import Canon.Lemmas.FurtherProofs.LaszloTheta.Subspaces

/-!
# Values of theta forms

The theta form of conditions at points has at the orbit vector of a word that glues a flat bundle
the determinant of the conditions on the sections of the bundle, up to a factor.

## Main results

* `LaszloTheta.IsThetaForm.apply_ne_zero`: the value is not zero if no sections satisfy the
  conditions.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FlatConnection LaszloLoops Module QuantumRep.SUn UpperHalfPlane

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n q r : ℕ}

/-- The lattice of the matrices that a word makes of the matrices of power series. -/
def wordLattice (r : ℕ) (w : List (RootFactor N)) :
    Submodule ℂ (Fin r × Fin N → LaurentSeries ℂ) :=
  (regularSeries _ 0).comap (rowsMul r (seriesMatrix (w.map monomialFactor))⁻¹.1)

/-- The coefficients of degrees `0`, ..., `m - 1`. -/
def coefficients (ι : Type*) (m : ℕ) : (ι → LaurentSeries ℂ) →ₗ[ℂ] Fin m × ι → ℂ where
  toFun x l := (x l.2).coeff l.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values at the points `x i` of a matrix of functions, combined by the covectors `lam i`. -/
def conditions (h : SurfaceGroupExtension g →* SL(2, ℝ)) (N n : ℕ) (x : Fin q → ℍ)
    (lam : Fin q → Fin r → ℂ) : regularPairs h n (Fin r × Fin N) →ₗ[ℂ] Fin q → Fin N → ℂ where
  toFun p i j := ∑ l, lam i l * p.1.1 (l, j) (x i)
  map_add' p p' := funext fun i => funext fun j => by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := funext fun i => funext fun j => by
    simp [mul_left_comm, Finset.mul_sum]

/-- The frames of theta forms as linear maps. -/
theorem IsThetaForm.exists_isFrame {hN : 2 ≤ N}
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ) (w : List (RootFactor N)) :
    ∃ (m : ℕ) (u : (Fin m × Fin r × Fin N → ℂ) →ₗ[ℂ] Fin r × Fin N → LaurentSeries ℂ),
      IsFrame (wordLattice r w) (regularSeries _ 0) (regularSeries _ m) u (coefficients _ m) ∧
      ∀ W, IsCompl W (regularSeries (Fin r) 0) →
        ∀ y : (Fin m × Fin r × Fin N → ℂ) →ₗ[ℂ] Fin r × Fin N → LaurentSeries ℂ,
          (∀ t, y t ∈ regularSeries _ 0) → (∀ t, u t - y t ∈ columnsIn N W) →
            Φ W (loopOrbitVector hN r w) = LinearMap.det (coefficients _ m ∘ₗ y) := by
  classical
  obtain ⟨m, u, hmem, hinj, hval⟩ := hΦ.exists_frame w
  refine ⟨m, Fintype.linearCombination ℂ u, ⟨fun x => ?_, fun t ht => hinj t ?_, fun x hx => ?_⟩,
    fun W hW y hy hyW => ?_⟩
  · simp only [Fintype.linearCombination_apply]
    exact hmem x
  · simpa only [Fintype.linearCombination_apply] using ht
  · refine ⟨fun h0 i k hk => ?_, fun h0 => funext fun l => h0 l.2 l.1 (by simp)⟩
    rcases lt_or_ge k 0 with hk0 | hk0
    · exact hx i k hk0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      exact congrFun h0 (⟨k, by omega⟩, i)
  · rw [hval W hW (fun k => y (Pi.single k 1)) (fun k => hy _) fun k => ?_,
      ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    · rfl
    · have h1 := hyW (Pi.single k 1)
      simpa [Fintype.linearCombination_apply_single] using h1

/-- The expansions of a matrix of functions. -/
def series (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) (ι : Type*) :
    regularPairs h n ι →ₗ[ℂ] ι → LaurentSeries ℂ :=
  (LinearMap.snd ℂ _ _).comp (regularPairs h n ι).subtype

variable {x : Fin q → ℍ} {lam : Fin q → Fin r → ℂ}

/-- The columns of a matrix of functions that satisfies the conditions. -/
theorem series_mem_columnsIn {o : regularPairs h n (Fin r × Fin N)}
    (ho : conditions h N n x lam o = 0) :
    series h n _ o ∈ columnsIn N (conditionSpace h n x lam) := fun j =>
  ⟨fun l => o.1.1 (l, j), fun l => o.2 (l, j), fun i => congrFun (congrFun ho i) j⟩

/-- **Components along the subspace of the conditions** of the values of a linear map. -/
theorem exists_linearMap_conditions
    (hW : IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0)) {K : Type*} [Finite K]
    (u : (K → ℂ) →ₗ[ℂ] Fin r × Fin N → LaurentSeries ℂ) :
    ∃ o : (K → ℂ) →ₗ[ℂ] regularPairs h n (Fin r × Fin N), conditions h N n x lam ∘ₗ o = 0 ∧
      ∀ t, u t - series h n _ (o t) ∈ regularSeries _ 0 := by
  classical
  have h1 : ∀ v : Fin r × Fin N → LaurentSeries ℂ, ∃ o : regularPairs h n (Fin r × Fin N),
      conditions h N n x lam o = 0 ∧ v - series h n _ o ∈ regularSeries _ 0 := fun v => by
    choose w hw p hp hwp using fun j => Submodule.mem_sup.1
      ((codisjoint_iff.1 hW.2).ge (Submodule.mem_top (x := fun l => v (l, j))))
    choose f hf hcond using hw
    refine ⟨⟨(fun a => f a.2 a.1, fun a => w a.2 a.1), fun a => hf a.2 a.1⟩,
      funext fun i => funext fun j => hcond j i, fun a k hk => ?_⟩
    have h2 : v a - w a.2 a.1 = p a.2 a.1 :=
      sub_eq_of_eq_add' (congrFun (hwp a.2) a.1).symm
    exact (congrArg (HahnSeries.coeff · k) h2).trans (hp a.2 a.1 k hk)
  have := Fintype.ofFinite K
  choose o ho ho' using fun k : K => h1 (u (Pi.single k 1))
  refine ⟨Fintype.linearCombination ℂ o, LinearMap.ext fun t => ?_, fun t => ?_⟩
  · simp [Fintype.linearCombination_apply, ho]
  · have h2 : u t - series h n _ (Fintype.linearCombination ℂ o t) =
        ∑ k, t k • (u (Pi.single k 1) - series h n _ (o k)) := by
      conv_lhs => rw [← (Pi.basisFun ℂ K).sum_repr t]
      simp [Fintype.linearCombination_apply, smul_sub]
    rw [h2]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (ho' k)

/-- The values of theta forms of conditions at the orbit vector of a word, as determinants. -/
theorem IsThetaForm.exists_apply_eq {hN : 2 ≤ N}
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ) (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) (x : Fin q → ℍ)
    (w : List (RootFactor N)) :
    ∃ (m : ℕ) (u : (Fin m × Fin r × Fin N → ℂ) →ₗ[ℂ] Fin r × Fin N → LaurentSeries ℂ),
      IsFrame (wordLattice r w) (regularSeries _ 0) (regularSeries _ m) u (coefficients _ m) ∧
      ∀ lam : Fin q → Fin r → ℂ, IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0) →
        ∃ o : (Fin m × Fin r × Fin N → ℂ) →ₗ[ℂ] regularPairs h n (Fin r × Fin N),
          conditions h N n x lam ∘ₗ o = 0 ∧ (∀ t, u t - series h n _ (o t) ∈ regularSeries _ 0) ∧
            Φ (conditionSpace h n x lam) (loopOrbitVector hN r w) =
              LinearMap.det (coefficients _ m ∘ₗ (u - series h n _ ∘ₗ o)) := by
  obtain ⟨m, u, hF, hval⟩ := hΦ.exists_isFrame w
  refine ⟨m, u, hF, fun lam hW => ?_⟩
  obtain ⟨o, ho, ho'⟩ := exists_linearMap_conditions hW u
  refine ⟨o, ho, ho', hval _ hW (u - series h n _ ∘ₗ o) ho' fun t => ?_⟩
  rw [LinearMap.sub_apply, sub_sub_cancel]
  exact series_mem_columnsIn (LinearMap.congr_fun ho t)

variable {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)}

/-- **The matrices of functions in the lattice of a gluing are families of sections**, and the
conditions are the equations on the sections. -/
theorem exists_sections
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hw : IsGluingOf h R w) (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h) :
    ∃ A : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (A z).det = 1) ∧
      ∀ o : regularPairs h n (Fin r × Fin N), series h n _ o ∈ wordLattice r w →
        ∃ u : Fin r → polarSections h R n,
          (∀ l (z : ℍ), (z : ℂ) ∉ markedOrbit h →
            (u l).1 z = (A z).mulVec fun j => o.1.1 (l, j) z) ∧
          ∀ lam : Fin q → Fin r → ℂ, sectionEquations h R n x lam u = fun i =>
            (A (x i)).mulVec (conditions h N n x lam o i) := by
  obtain ⟨A, B, hA, hdet, hR, hB, -, hAB⟩ := hw
  refine ⟨A, hdet, fun o ho => ?_⟩
  choose u hu hul using fun l => exists_section (f := fun j => o.1.1 (l, j))
    (v := fun j => o.1.2 (l, j)) hA hR hB hAB hI (fun j => o.2 (l, j)) fun i => ho (l, i)
  refine ⟨fun l => ⟨u l, hu l⟩, hul, fun lam => funext fun i => ?_⟩
  rw [sectionEquations_apply]
  funext k
  simp only [hul _ _ (hx i), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, conditions, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

/-- **The value of a theta form is not zero** at the orbit vector of a gluing of a bundle if no
sections of the bundle satisfy the conditions. -/
theorem IsThetaForm.apply_ne_zero {hN : 2 ≤ N}
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hw : IsGluingOf h R w) (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h)
    (hW : IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0))
    (hker : (sectionEquations h R n x lam).ker = ⊥) :
    Φ (conditionSpace h n x lam) (loopOrbitVector hN r w) ≠ 0 := by
  obtain ⟨m, u, hF, hval⟩ := hΦ.exists_apply_eq h n x w
  obtain ⟨o, ho, ho', hval⟩ := hval lam hW
  obtain ⟨A, hdet, hA⟩ := exists_sections (n := n) (r := r) hI hw hx
  rw [hval]
  refine hF.det_ne_zero ho' fun t ht => sub_eq_zero.1 ?_
  rw [LinearMap.sub_apply, sub_sub_cancel] at ht ⊢
  obtain ⟨v, hv, hv'⟩ := hA _ ht
  have hv0 := LinearMap.ker_eq_bot'.1 hker v <| by
    rw [hv' lam, show conditions h N n x lam (o t) = 0 from LinearMap.congr_fun ho t]
    exact funext fun i => Matrix.mulVec_zero _
  refine series_eq_zero hI (o t).2 fun a z hz => ?_
  have h1 := hv a.1 z hz
  rw [hv0] at h1
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero ((hdet z hz).trans_ne one_ne_zero) h1.symm) a.2

end LaszloTheta
