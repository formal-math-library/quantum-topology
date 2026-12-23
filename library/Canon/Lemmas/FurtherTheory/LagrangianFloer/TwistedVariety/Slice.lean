/-
Slices for the conjugation of twisted representations.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.FamilyForm
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.ZeroSet

/-!
# Slices for conjugation

A twisted representation is conjugate to itself by `±1` only, and a complement of the infinitesimal
conjugations in the tangent space is the tangent space of a family which meets the classes of all
nearby representations.

## Main definitions

* `FurtherTheory.LagrangianFloer.conjugator c`: elements of `SL₂(ℂ)` near `1`.

## Main results

* `FurtherTheory.LagrangianFloer.eventually_exists_conjugation`: nearby tuples meet the slice.
* `FurtherTheory.LagrangianFloer.exists_slice`: the family.
-/

open Matrix FarTopology.SkeinFloer Filter Topology Function Module
open scoped MatrixGroups Matrix.Norms.Operator ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {g : ℕ} {y : SurfaceTuple g}

/-- The traceless matrices by their entries. -/
def slMatrix : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun c := !![c 0, c 1; c 2, -c 0]
  map_add' c d := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' t c := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Their trace. -/
theorem trace_slMatrix (c : Fin 3 → ℂ) : (slMatrix c).trace = 0 := by
  simp [slMatrix, trace_fin_two]

/-- The entries determine the matrix. -/
theorem slMatrix_injective : Injective slMatrix := fun c d h => by
  have h' := fun i j => congrFun (congrFun h i) j
  funext i
  fin_cases i
  exacts [h' 0 0, h' 0 1, h' 1 0]

/-- A family of elements of `SL₂(ℂ)` through `1` with all tangent vectors. -/
def conjugator (c : Fin 3 → ℂ) : SL(2, ℂ) :=
  ⟨!![Complex.exp (c 0), c 1; c 2, Complex.exp (-c 0) * (1 + c 1 * c 2)], by
    rw [det_fin_two_of, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring⟩

/-- The family is holomorphic, with derivative `slMatrix` at `0`. -/
theorem hasFDerivAt_conjugator : AnalyticAt ℂ (fun c => (conjugator c).1) 0 ∧
    HasFDerivAt (fun c => (conjugator c).1) slMatrix.toContinuousLinearMap 0 := by
  let p : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := fun i => ContinuousLinearMap.proj i
  have hp : ∀ i, HasFDerivAt (fun c : Fin 3 → ℂ => c i) (p i) 0 := fun i => (p i).hasFDerivAt
  have ha : ∀ i, AnalyticAt ℂ (fun c : Fin 3 → ℂ => c i) 0 := fun i => (p i).analyticAt 0
  have h : ∀ i j, AnalyticAt ℂ (fun c => (conjugator c).1 i j) 0 ∧ ∃ L : (Fin 3 → ℂ) →L[ℂ] ℂ,
      HasFDerivAt (fun c => (conjugator c).1 i j) L 0 ∧ ∀ v, L v = slMatrix v i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨(ha 0).cexp, _, (hp 0).cexp, fun v => by simp [slMatrix, p]⟩
    · exact ⟨ha 1, _, hp 1, fun v => rfl⟩
    · exact ⟨ha 2, _, hp 2, fun v => rfl⟩
    · exact ⟨(ha 0).neg.cexp.mul (analyticAt_const.add ((ha 1).mul (ha 2))), _,
        (hp 0).neg.cexp.mul (((hp 1).mul (hp 2)).const_add 1), fun v => by simp [slMatrix, p]⟩
  choose h1 L hL hL' using h
  refine ⟨(arrayToMatrix.analyticAt _).comp (x := 0)
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => h1 i j), ?_⟩
  have h2 := arrayToMatrix.hasFDerivAt.comp (0 : Fin 3 → ℂ)
    (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => hL i j)
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  ext i j
  exact hL' i j v

/-- At `0` the family takes the value `1`. -/
theorem conjugator_zero : conjugator 0 = 1 := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjugator]

/-- A matrix as an array of numbers. -/
def matrixToArray : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).symm.toLinearMap

/-- The adjugate of two by two matrices is linear. -/
def adjugateMap : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.adjugate
      map_add' := fun A B => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]
      map_smul' := fun c A => by simp [Matrix.adjugate_smul] }

/-- Conjugation by the family is holomorphic. -/
theorem analyticAt_conjugation_conjugator (y : SurfaceTuple g) :
    AnalyticAt ℂ (fun p : SurfaceTuple g × (Fin 3 → ℂ) => conjugation (conjugator p.2) p.1)
      (y, 0) := by
  have h1 : AnalyticAt ℂ (fun p : SurfaceTuple g × (Fin 3 → ℂ) => (conjugator p.2).1) (y, 0) :=
    hasFDerivAt_conjugator.1.comp_of_eq analyticAt_snd rfl
  refine AnalyticAt.pi fun s => ?_
  have h2 : AnalyticAt ℂ (fun p : SurfaceTuple g × (Fin 3 → ℂ) => matrixAt p.1 s) (y, 0) :=
    ((arrayToMatrix.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin g ⊕ Fin g => Fin 2 → Fin 2 → ℂ) s)).comp
        (ContinuousLinearMap.fst ℂ (SurfaceTuple g) (Fin 3 → ℂ))).analyticAt _
  exact (matrixToArray.analyticAt _).comp (x := (y, 0))
    ((h1.mul h2).mul (analyticAt_adjugate_matrix h1))

/-- Its derivative consists of the infinitesimal conjugations. -/
theorem hasFDerivAt_conjugation_conjugator (y : SurfaceTuple g) :
    ∃ L : (Fin 3 → ℂ) →L[ℂ] SurfaceTuple g,
      HasFDerivAt (fun c => conjugation (conjugator c) y) L 0 ∧
        ∀ c, L c = conjVector y (slMatrix c) := by
  have h1 := hasFDerivAt_conjugator.2
  have h2 : HasFDerivAt (fun c => (conjugator c).1.adjugate)
      (adjugateMap.comp slMatrix.toContinuousLinearMap) 0 := adjugateMap.hasFDerivAt.comp 0 h1
  refine ⟨_, hasFDerivAt_pi.2 fun s => matrixToArray.hasFDerivAt.comp (0 : Fin 3 → ℂ)
    ((h1.mul_const' (matrixAt y s)).mul' h2), fun c => funext fun s => ?_⟩
  have h3 : (slMatrix c).adjugate = -slMatrix c :=
    adjugate_eq_neg_of_trace_eq_zero (trace_slMatrix c)
  refine congrArg Matrix.of.symm ?_
  show (conjugator 0).1 * matrixAt y s * (slMatrix c).adjugate +
    slMatrix c * matrixAt y s * (conjugator 0).1.adjugate = _
  rw [conjugator_zero, h3]
  simp
  abel

/-- **Nearby tuples have conjugates in the slice** given by linear equations of which the
infinitesimal conjugations solve none. -/
theorem eventually_exists_conjugation (y : SurfaceTuple g) {l : SurfaceTuple g →L[ℂ] (Fin 3 → ℂ)}
    (hl : ∀ c, l (conjVector y (slMatrix c)) = c) {N : Set (SurfaceTuple g)} (hN : N ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y, ∃ A : SL(2, ℂ), conjugation A z ∈ N ∧ l (conjugation A z - y) = 0 := by
  let k : SurfaceTuple g × (Fin 3 → ℂ) → SurfaceTuple g := fun p =>
    conjugation (conjugator p.2) p.1
  have hk : AnalyticAt ℂ k (y, 0) := analyticAt_conjugation_conjugator y
  have hky : k (y, 0) = y := by
    show conjugation (conjugator 0) y = y
    rw [conjugator_zero, conjugation_one]
  let f : SurfaceTuple g × (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun p => l (k p - y)
  have hf : AnalyticAt ℂ f (y, 0) :=
    (l.analyticAt _).comp (x := (y, (0 : Fin 3 → ℂ))) (hk.sub analyticAt_const)
  obtain ⟨L, hL, hLc⟩ := hasFDerivAt_conjugation_conjugator y
  have hinr : fderiv ℂ f (y, 0) ∘L .inr ℂ (SurfaceTuple g) (Fin 3 → ℂ) = .id ℂ _ := by
    have h1 := hf.differentiableAt.hasFDerivAt.comp (0 : Fin 3 → ℂ) (hasFDerivAt_prodMk_right y 0)
    have h2 : HasFDerivAt (fun c => f (y, c)) (l ∘L L) 0 :=
      l.hasFDerivAt.comp (0 : Fin 3 → ℂ) (hL.sub_const y)
    rw [h1.unique h2]
    ext1 c
    exact (congrArg l (hLc c)).trans (hl c)
  have hinv : (fderiv ℂ f (y, 0) ∘L .inr ℂ (SurfaceTuple g) (Fin 3 → ℂ)).IsInvertible :=
    hinr ▸ ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩
  have hc : ContDiffAt ℂ ω f (y, 0) := hf.contDiffAt
  let h := hc.implicitFunction (by simp) hinv
  have h0 : h y = 0 := hc.implicitFunction_apply_self (by simp) hinv
  have hcont : ContinuousAt (fun z => k (z, h z)) y := by
    refine ContinuousAt.comp_of_eq (g := k) hk.continuousAt (continuousAt_id.prodMk
      (hc.contDiffAt_implicitFunction (by simp) hinv).continuousAt) (Prod.ext rfl h0)
  have hNy : ∀ᶠ z in 𝓝 y, k (z, h z) ∈ N := hcont.eventually_mem (by rwa [h0, hky])
  filter_upwards [hNy, hc.eventually_apply_implicitFunction (by simp) hinv] with z hz hfz
  refine ⟨conjugator (h z), hz, hfz.trans ?_⟩
  show l (k (y, 0) - y) = 0
  rw [hky, sub_self, map_zero]

/-- The entries of a matrix up to multiples of `1`. -/
def slCoords : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun M => ![M 0 0 - M 1 1, M 0 1, M 1 0]
    map_add' := fun M N => by ext i; fin_cases i <;> simp; ring
    map_smul' := fun t M => by ext i; fin_cases i <;> simp; ring }

/-- Every value is taken at a traceless matrix. -/
theorem exists_slCoords_eq (c : Fin 3 → ℂ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 ∧ slCoords M = c := by
  refine ⟨!![c 0 / 2, c 1; c 2, -(c 0 / 2)], by simp [trace_fin_two], ?_⟩
  ext i
  fin_cases i <;> simp [slCoords]

/-- The equations of the slice at `y`. -/
def sliceEquations (y : SurfaceTuple g) (l : SurfaceTuple g →L[ℂ] (Fin 3 → ℂ))
    (z : SurfaceTuple g) : (Fin g ⊕ Fin g → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (fun s => (matrixAt z s).det - 1, slCoords (Matrix.of (relatorPrefix (4 * g) z)), l (z - y))

/-- The equations are holomorphic. -/
theorem analyticAt_sliceEquations (y : SurfaceTuple g) (l : SurfaceTuple g →L[ℂ] (Fin 3 → ℂ))
    (z : SurfaceTuple g) : AnalyticAt ℂ (sliceEquations y l) z := by
  have h1 : ∀ s, AnalyticAt ℂ (fun z : SurfaceTuple g => (matrixAt z s).det) z := fun s => by
    have h := fun i j => analyticAt_matrixAt s i j z
    simp only [det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have h2 := (slCoords.analyticAt _).comp (x := z)
    (analyticAt_familyPrefix (σ := id) analyticAt_id (4 * g))
  exact (AnalyticAt.pi fun s => (h1 s).sub analyticAt_const).prod
    (h2.prod ((l.analyticAt _).comp (x := z) (analyticAt_id.sub analyticAt_const)))

/-- Their derivative at a twisted representation. -/
theorem fderiv_sliceEquations (hy : y ∈ twistedRepresentations g)
    (l : SurfaceTuple g →L[ℂ] (Fin 3 → ℂ)) (v : SurfaceTuple g) :
    fderiv ℂ (sliceEquations y l) y v =
      (fun s => (letterVariation y v s).trace, -slCoords (relatorCocycle (4 * g) y v), l v) := by
  have hP : HasFDerivAt (fun z => Matrix.of (relatorPrefix (4 * g) z))
      (arrayToMatrix ∘L fderiv ℂ (relatorPrefix (4 * g)) y) y :=
    arrayToMatrix.hasFDerivAt.comp y (differentiable_relatorPrefix _ y).hasFDerivAt
  have h : HasFDerivAt (sliceEquations y l) _ y :=
    (hasFDerivAt_pi.2 fun s => (hasFDerivAt_det_matrixAt y s).sub_const 1).prodMk
      ((slCoords.hasFDerivAt.comp y hP).prodMk
        (l.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)))
  have hv : relatorCocycle (4 * g) y v = -Matrix.of (fderiv ℂ (relatorPrefix (4 * g)) y v) := by
    show Matrix.of (fderiv ℂ (relatorPrefix (4 * g)) y v) *
      (Matrix.of (relatorPrefix (4 * g) y)).adjugate = _
    rw [relatorPrefix_last, hy.2, adjugate_neg_one, mul_neg, mul_one]
  rw [h.fderiv, hv, map_neg, neg_neg]
  rfl

/-- Traceless matrices are given by their entries. -/
theorem exists_slMatrix_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) :
    ∃ c, slMatrix c = X := by
  refine ⟨![X 0 0, X 0 1, X 1 0], ?_⟩
  rw [trace_fin_two] at hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slMatrix]
  linear_combination -hX

/-- The derivative of the equations is onto. -/
theorem surjective_fderiv_sliceEquations (hy : y ∈ twistedRepresentations g)
    {l : SurfaceTuple g →L[ℂ] (Fin 3 → ℂ)} (hl : ∀ c, l (conjVector y (slMatrix c)) = c) :
    Surjective (fderiv ℂ (sliceEquations y l) y) := by
  rintro ⟨a, b, c⟩
  let v₁ : SurfaceTuple g := fun s => (a s / 2) • y s
  have h1 : ∀ s, (letterVariation y v₁ s).trace = a s := fun s => by
    have h : letterVariation y v₁ s = (a s / 2) • 1 := by
      show Matrix.of ((a s / 2) • y s) * (matrixAt y s).adjugate = _
      rw [← smul_of, smul_mul, show Matrix.of (y s) = matrixAt y s from rfl, mul_adjugate, hy.1 s,
        one_smul]
    rw [h, trace_smul, trace_one]
    simp
  obtain ⟨Q, hQ, hQb⟩ := exists_slCoords_eq (-(b + slCoords (relatorCocycle (4 * g) y v₁)))
  obtain ⟨v₂, h2, h2Q⟩ := exists_relatorCocycle_eq hy hQ
  let v₃ : SurfaceTuple g := conjVector y (slMatrix (c - l v₁ - l v₂))
  have h3 : (∀ s, (letterVariation y v₃ s).trace = 0) ∧ relatorCocycle (4 * g) y v₃ = 0 :=
    mem_twistedTangent.1 (conjVector_mem_twistedTangent hy _)
  refine ⟨v₁ + v₂ + v₃, ?_⟩
  rw [map_add, map_add, fderiv_sliceEquations hy, fderiv_sliceEquations hy,
    fderiv_sliceEquations hy, h3.2, h2Q, hQb, hl, map_zero, neg_zero]
  simp only [h1, h2, h3.1, Prod.mk_add_mk]
  refine Prod.ext (funext fun s => by simp) (Prod.ext ?_ ?_)
  · simp
  · simp

/-- Near a twisted representation the equations have twisted representations as solutions. -/
theorem eventually_mem_twistedRepresentations (hy : y ∈ twistedRepresentations g)
    (l : SurfaceTuple g →L[ℂ] (Fin 3 → ℂ)) :
    ∀ᶠ z in 𝓝 y, sliceEquations y l z = 0 → z ∈ twistedRepresentations g := by
  have hc : ContinuousAt (fun z => relatorPrefix (4 * g) z 0 0) y :=
    continuousAt_pi.1 (continuousAt_pi.1 (differentiable_relatorPrefix (4 * g) y).continuousAt 0) 0
  have h0 : relatorPrefix (4 * g) y 0 0 ≠ 1 := by
    have h : commutatorProduct y 0 0 = -1 := by simp [hy.2]
    rw [← relatorPrefix_last] at h
    exact fun h' => by norm_num [h'] at h
  filter_upwards [hc.eventually_ne h0] with z hz h
  have hd : ∀ s, (matrixAt z s).det = 1 := fun s => sub_eq_zero.1 (congrFun (congrArg Prod.fst h) s)
  have hP : slCoords (commutatorProduct z) = 0 := by
    rw [← relatorPrefix_last]
    exact congrArg (fun p => p.2.1) h
  have h1 : commutatorProduct z 0 0 - commutatorProduct z 1 1 = 0 := congrFun hP 0
  have h2 : commutatorProduct z 0 1 = 0 := congrFun hP 1
  have h3 : commutatorProduct z 1 0 = 0 := congrFun hP 2
  have h4 := det_commutatorProduct_of_det hd
  rw [det_fin_two, h2, zero_mul, sub_zero, ← sub_eq_zero.1 h1] at h4
  have h5 : commutatorProduct z 0 0 = -1 :=
    (mul_self_eq_one_iff.1 h4).resolve_left fun h => hz (by rw [← h, ← relatorPrefix_last]; rfl)
  refine ⟨hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  exacts [by simpa using h5, by simpa using h2, by simpa using h3,
    by simpa using (sub_eq_zero.1 h1).symm.trans h5]

/-- **Slices.**  The classes of the twisted representations near a given one are those of a
holomorphic family transverse to the infinitesimal conjugations. -/
theorem exists_slice {n : ℕ} {y : SurfaceTuple (n + 1)} (hy : y ∈ twistedRepresentations (n + 1)) :
    ∃ ψ : Coord (n * 3) × Coord (n * 3) → SurfaceTuple (n + 1), AnalyticAt ℂ ψ 0 ∧ ψ 0 = y ∧
      (∀ᶠ u in 𝓝 0, ψ u ∈ twistedRepresentations (n + 1)) ∧
      (∀ u X, X.trace = 0 → fderiv ℂ ψ 0 u = conjVector y X → u = 0) ∧
      (∀ v ∈ twistedTangent y, ∃ u X, v = fderiv ℂ ψ 0 u + conjVector y X) ∧
      ∀ N ∈ 𝓝 (0 : Coord (n * 3) × Coord (n * 3)), ∀ᶠ z in 𝓝 y,
        z ∈ twistedRepresentations (n + 1) → ∃ A : SL(2, ℂ), ∃ u ∈ N, conjugation A z = ψ u := by
  obtain ⟨L, -, hL⟩ := hasFDerivAt_conjugation_conjugator y
  obtain ⟨l', hl'⟩ := (L : (Fin 3 → ℂ) →ₗ[ℂ] SurfaceTuple (n + 1)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c hc => slMatrix_injective
      ((eq_zero_of_conjVector_eq_zero hy (trace_slMatrix c) ((hL c).symm.trans hc)).trans
        (map_zero slMatrix).symm))
  let l : SurfaceTuple (n + 1) →L[ℂ] (Fin 3 → ℂ) := l'.toContinuousLinearMap
  have hl : ∀ c, l (conjVector y (slMatrix c)) = c := fun c => by
    rw [← hL]
    exact LinearMap.congr_fun hl' c
  have hF0 : ∀ z ∈ twistedRepresentations (n + 1), l (z - y) = 0 → sliceEquations y l z = 0 :=
    fun z hz hlz => Prod.ext (funext fun s => sub_eq_zero.2 (hz.1 s)) (Prod.ext (by
      show slCoords (Matrix.of (relatorPrefix _ z)) = 0
      rw [relatorPrefix_last, hz.2]
      ext i
      fin_cases i <;> simp [slCoords]) hlz)
  obtain ⟨ψ, ⟨hψ, hψ0, hinj, hS, hmap⟩, hker⟩ := exists_isParametrisation_zeroSet
    (E := Coord (n * 3) × Coord (n * 3)) (by simp [finrank_pi_fintype]; ring)
    (analyticAt_sliceEquations y l y) (hF0 y hy (by rw [sub_self, map_zero]))
    (surjective_fderiv_sliceEquations hy hl)
  refine ⟨ψ, hψ, hψ0, ?_, fun u X hX hu => ?_, fun v hv => ?_, fun N hN => ?_⟩
  · have h := eventually_mem_twistedRepresentations hy l
    rw [← hψ0] at h
    filter_upwards [hS, hψ.continuousAt.eventually h] with u h1 h2
    rw [hψ0] at h2
    exact h2 h1
  · obtain ⟨c, rfl⟩ := exists_slMatrix_eq hX
    have h := (hker _).2 ⟨u, rfl⟩
    rw [fderiv_sliceEquations hy, hu, hl] at h
    have hc : c = 0 := congrArg (fun p => p.2.2) h
    refine hinj (hu.trans ?_)
    rw [← hL, hc, map_zero, map_zero]
  · obtain ⟨u, hu⟩ := (hker (v - conjVector y (slMatrix (l v)))).1 (by
      have h := mem_twistedTangent.1 hv
      have h' := mem_twistedTangent.1 (conjVector_mem_twistedTangent hy (slMatrix (l v)))
      rw [map_sub, fderiv_sliceEquations hy, fderiv_sliceEquations hy, h.2, h'.2, hl, funext h.1,
        funext h'.1]
      exact sub_self _)
    exact ⟨u, _, by rw [hu, sub_add_cancel]⟩
  · obtain ⟨N', hN', hN'S⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hmap (image_mem_map hN))
    filter_upwards [eventually_exists_conjugation y hl hN'] with z ⟨A, hAN, hAl⟩ hz
    obtain ⟨u, hu, h⟩ := hN'S ⟨hAN, hF0 _ (conjugation_mem_twistedRepresentations A hz) hAl⟩
    exact ⟨A, u, hu, h.symm⟩

end FurtherTheory.LagrangianFloer

end
