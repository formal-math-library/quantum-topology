/-
The symplectic form along holomorphic families of twisted representations.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TangentForm

/-!
# The form along holomorphic families of twisted representations

The derivative of a family of twisted representations consists of tangent vectors, and the pull back
of the symplectic form by a holomorphic family is holomorphic and closed.

## Main results

* `FurtherTheory.LagrangianFloer.fderiv_mem_twistedTangent`
* `FurtherTheory.LagrangianFloer.analyticAt_twistedSurfaceForm`
* `FurtherTheory.LagrangianFloer.fderiv_twistedSurfaceForm_cyclic`: closedness.
-/

open Matrix FarTopology.SkeinFloer Filter Topology
open scoped MatrixGroups Matrix.Norms.Operator

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Words

variable {g : ℕ} {E : Type*}

/-- A letter of the relator along a family. -/
def familyLetter (σ : E → SurfaceTuple g) (p : (Fin g ⊕ Fin g) × Bool) (y : E) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  bif p.2 then matrixAt (σ y) p.1 else (matrixAt (σ y) p.1).adjugate

/-- A prefix of the relator along a family. -/
def familyPrefix (σ : E → SurfaceTuple g) (i : ℕ) (y : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (relatorPrefix i (σ y))

/-- A prefix is the product of its letters. -/
theorem familyPrefix_eq (σ : E → SurfaceTuple g) (i : ℕ) (y : E) :
    familyPrefix σ i y = (((surfaceWord g).take i).map fun p => familyLetter σ p y).prod := by
  have h : surfaceLetters (σ y) = (surfaceWord g).map fun p => familyLetter σ p y := by
    simp [surfaceLetters, surfaceWord, commutatorLetters, familyLetter, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  show ((surfaceLetters (σ y)).take i).prod = _
  rw [h, List.map_take]

end Words

variable {g : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : E → SurfaceTuple g}
  {x : E}

/-- The prefixes are polynomials. -/
theorem analyticAt_familyPrefix (hσ : AnalyticAt ℂ σ x) (i : ℕ) :
    AnalyticAt ℂ (familyPrefix σ i) x := by
  have h : AnalyticAt ℂ (relatorPrefix (g := g) i) (σ x) := by
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    have e : ∀ y : SurfaceTuple g, relatorPrefix i y =
      (((surfaceWord g).take i).map fun p => familyLetter id p y).prod := familyPrefix_eq id i
    simp only [e]
    refine analyticAt_list_prod _ (fun p y => familyLetter id p y) (fun p _ c d => ?_) a b
    rcases p with ⟨s, _ | _⟩
    · exact analyticAt_adjugate (fun i j => analyticAt_matrixAt s i j _) c d
    · exact analyticAt_matrixAt s c d _
  exact (arrayToMatrix.analyticAt _).comp (x := x) (h.comp hσ)

/-- The cocycle of a tangent vector of the family is a logarithmic derivative. -/
theorem relatorCocycle_fderiv (hσ : DifferentiableAt ℂ σ x) (i : ℕ) (v : E) :
    relatorCocycle i (σ x) (fderiv ℂ σ x v) =
      logDeriv' (familyPrefix σ i) (fun y => (familyPrefix σ i y).adjugate) x v := by
  have h : HasFDerivAt (familyPrefix σ i) (arrayToMatrix ∘L
      (fderiv ℂ (relatorPrefix i) (σ x) ∘L fderiv ℂ σ x)) x :=
    arrayToMatrix.hasFDerivAt.comp x
      ((differentiable_relatorPrefix i _).hasFDerivAt.comp x hσ.hasFDerivAt)
  rw [logDeriv']
  erw [h.fderiv]
  rfl

/-- The derivative of the determinant at a generator. -/
theorem hasFDerivAt_det_matrixAt (y : SurfaceTuple g) (s : Fin g ⊕ Fin g) :
    HasFDerivAt (fun z : SurfaceTuple g => (matrixAt z s).det)
      (letterTrace y s).toContinuousLinearMap y := by
  let L : Fin 2 → Fin 2 → SurfaceTuple g →L[ℂ] ℂ := fun r c =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) c).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) r).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ⊕ Fin g => Fin 2 → Fin 2 → ℂ) s))
  have hd : ∀ r c, HasFDerivAt (fun z : SurfaceTuple g => matrixAt z s r c) (L r c) y :=
    fun r c => (L r c).hasFDerivAt
  have h := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => det_fin_two _)).congr_fderiv ?_
  ext v
  have hL : ∀ r c, L r c v = matrixAt v s r c := fun _ _ => rfl
  show _ = (matrixAt v s * (matrixAt y s).adjugate).trace
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, hL]
  ring

/-- **Derivatives of families of twisted representations are tangent vectors.** -/
theorem fderiv_mem_twistedTangent (hσ : AnalyticAt ℂ σ x)
    (h : ∀ᶠ y in 𝓝 x, σ y ∈ twistedRepresentations g) (v : E) :
    fderiv ℂ σ x v ∈ twistedTangent (σ x) := by
  rw [mem_twistedTangent]
  refine ⟨fun s => ?_, ?_⟩
  · have h1 := ((hasFDerivAt_det_matrixAt (σ x) s).comp x hσ.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) x).congr_of_eventuallyEq (h.mono fun y hy => hy.1 s))
    exact congrArg (fun L : E →L[ℂ] ℂ => L v) h1
  · rw [relatorCocycle_fderiv hσ.differentiableAt]
    exact logDeriv'_eq_zero_of_eventuallyEq (M := -1)
      (h.mono fun y hy => (relatorPrefix_last (σ y)).trans hy.2) v

/-- The logarithmic derivative of a prefix along a family. -/
abbrev prefixLog (σ : E → SurfaceTuple g) (i : ℕ) (y v : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  logDeriv' (familyPrefix σ i) (fun y => (familyPrefix σ i y).adjugate) y v

/-- The pulled back form along the chain of prefixes. -/
theorem twistedSurfaceForm_eq_sum (hσ : DifferentiableAt ℂ σ x) (u w : E) :
    twistedSurfaceForm σ x u w = (1 / 2 : ℂ) * ∑ j ∈ Finset.range (4 * g),
      edgeForm matrixTrace (prefixLog σ j x u) (prefixLog σ j x w) (prefixLog σ (j + 1) x u)
        (prefixLog σ (j + 1) x w) := by
  simp only [prefixLog, ← relatorCocycle_fderiv hσ]
  simp only [twistedSurfaceForm, twistedCharacterForm, LinearMap.compl₁₂_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, smul_eq_mul,
    LinearMap.BilinForm.flip_apply]
  rfl

/-- The adjugate of an analytic matrix is analytic. -/
theorem analyticAt_adjugate_matrix {f : E → Matrix (Fin 2) (Fin 2) ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => (f y).adjugate) x := by
  have h : ∀ a b, AnalyticAt ℂ (fun y => f y a b) x := fun a b =>
    ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.analyticAt _).comp (x := x) hf
  have h' : AnalyticAt ℂ (fun y a b => (f y).adjugate a b) x :=
    AnalyticAt.pi fun a => AnalyticAt.pi fun b => analyticAt_adjugate h a b
  exact (arrayToMatrix.analyticAt _).comp (x := x) h'

/-- **The pulled back form is holomorphic.** -/
theorem analyticAt_twistedSurfaceForm (hσ : AnalyticAt ℂ σ x) (u w : E) :
    AnalyticAt ℂ (fun y => twistedSurfaceForm σ y u w) x := by
  have hr : ∀ j c, AnalyticAt ℂ (fun y => prefixLog σ j y c) x := fun j c => by
    have hP := analyticAt_familyPrefix hσ j
    exact ((((ContinuousLinearMap.apply ℂ (Matrix (Fin 2) (Fin 2) ℂ) c).analyticAt _).comp
      (x := x) hP.fderiv).mul (analyticAt_adjugate_matrix hP) :)
  have htr : ∀ a b c d, AnalyticAt ℂ (fun y => matrixTrace (prefixLog σ a y b * prefixLog σ c y d))
      x := fun a b c d => ((matrixTrace.toContinuousLinearMap).analyticAt _).comp (x := x)
    ((hr a b).mul (hr c d))
  refine ((analyticAt_const (v := (1 / 2 : ℂ))).mul (Finset.analyticAt_fun_sum
    (Finset.range (4 * g)) fun j _ => (htr j u (j + 1) w).sub (htr j w (j + 1) u))).congr ?_
  filter_upwards [hσ.eventually_analyticAt] with y hy
  exact (twistedSurfaceForm_eq_sum hy.differentiableAt u w).symm

/-- A sum over the letters of a word. -/
theorem letterSum_eq_sum_map {α : Type*} (T : α → ℂ) (L : List (α × Bool)) :
    letterSum T L = (L.map fun p => bif p.2 then T p.1 else -T p.1).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, _ | _⟩ := p <;> simp [letterSum, ih]

/-- The letters along a family are analytic. -/
theorem analyticAt_familyLetter (hσ : AnalyticAt ℂ σ x) (p : (Fin g ⊕ Fin g) × Bool) :
    AnalyticAt ℂ (familyLetter σ p) x := by
  have h : AnalyticAt ℂ (fun y => matrixAt (σ y) p.1) x :=
    (arrayToMatrix.analyticAt _).comp (x := x) (AnalyticAt.pi fun a => AnalyticAt.pi fun b =>
      ((analyticAt_matrixAt p.1 a b (σ x)).comp hσ :))
  obtain ⟨s, _ | _⟩ := p
  exacts [analyticAt_adjugate_matrix h, h]

/-- **The pulled back form is closed.** -/
theorem fderiv_twistedSurfaceForm_cyclic (hσ : AnalyticAt ℂ σ x)
    (h : ∀ᶠ y in 𝓝 x, σ y ∈ twistedRepresentations g) (u v w : E) :
    fderiv ℂ (fun y => twistedSurfaceForm σ y v w) x u +
      fderiv ℂ (fun y => twistedSurfaceForm σ y w u) x v +
        fderiv ℂ (fun y => twistedSurfaceForm σ y u v) x w = 0 := by
  let Q : ℕ → E → Matrix (Fin 2) (Fin 2) ℂ := fun j y => (familyPrefix σ j y).adjugate
  let D : (Fin g ⊕ Fin g) × Bool → E → Matrix (Fin 2) (Fin 2) ℂ := fun p c =>
    fderiv ℂ (familyLetter σ p) x c * (familyLetter σ p x).adjugate
  have hdetL : ∀ p, ∀ᶠ y in 𝓝 x, (familyLetter σ p y).det = 1 := by
    rintro ⟨s, _ | _⟩
    · exact h.mono fun y hy => by simp [familyLetter, det_adjugate, hy.1 s]
    · exact h.mono fun y hy => hy.1 s
  have hdet : ∀ j, ∀ᶠ y in 𝓝 x, (familyPrefix σ j y).det = 1 := fun j => by
    filter_upwards [eventually_all.2 hdetL] with y hy
    rw [familyPrefix_eq, ← Matrix.coe_detMonoidHom, map_list_prod]
    refine List.prod_eq_one fun c hc => ?_
    simp only [List.mem_map] at hc
    obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hc
    exact hy p
  have hP := fun j => analyticAt_familyPrefix hσ j
  have hQ := fun j => fderiv_adjugate_of_det_eq_one (hP j) (hdet j)
  have key := sum_fderiv_chainForm matrixTrace.toContinuousLinearMap
    (fun a b => Matrix.trace_mul_comm a b) (P := familyPrefix σ) (Q := Q) (N := 4 * g)
    (fun j _ => (hP j).contDiffAt) (fun j _ => (hQ j).1)
    (u := u) (v := v) (w := w) (fun j _ a _ => (hQ j).2 a)
  have hlen : (surfaceWord g).length = 4 * g := by
    simp [surfaceWord, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]
  -- the increment of the logarithmic derivative along one letter
  have hlet : ∀ (j : ℕ) (hj : j < (surfaceWord g).length) (c : E),
      prefixLog σ (j + 1) x c - prefixLog σ j x c =
        familyPrefix σ j x * D (surfaceWord g)[j] c * (familyPrefix σ j x).adjugate := by
    intro j hj c
    rw [sub_eq_iff_eq_add']
    refine logDeriv'_mul (hP j).differentiableAt
      (analyticAt_familyLetter hσ (surfaceWord g)[j]).differentiableAt
      (Eventually.of_forall fun y => ?_) (hdetL _).self_of_nhds c
    rw [familyPrefix_eq, familyPrefix_eq, List.map_take, List.map_take,
      List.prod_take_succ _ _ (by simpa using hj), List.getElem_map]
  -- the letters cancel with their inverses
  let T : Fin g ⊕ Fin g → ℂ := fun s =>
    tripleForm matrixTrace (D (s, true) u) (D (s, true) v) (D (s, true) w)
  have hT : ∀ p : (Fin g ⊕ Fin g) × Bool, tripleForm matrixTrace (D p u) (D p v) (D p w) =
      bif p.2 then T p.1 else -T p.1 := by
    rintro ⟨s, _ | _⟩
    · have hval : ∀ c, D (s, false) c = -((familyLetter σ (s, true) x).adjugate * D (s, true) c *
          familyLetter σ (s, true) x) := fun c => by
        have h1 := (fderiv_adjugate_of_det_eq_one (analyticAt_familyLetter hσ (s, true))
          (hdetL _)).2 c
        have h2 : (familyLetter σ (s, false) x).adjugate = familyLetter σ (s, true) x :=
          (adjugate_adjugate _ (by simp)).trans (by simp; rfl)
        show fderiv ℂ (fun y => (familyLetter σ (s, true) y).adjugate) x c * _ = _
        rw [h1, h2]
        simp only [D, neg_mul, mul_assoc]
      rw [hval, hval, hval, tripleForm_neg, tripleForm_conj matrixTrace
        (fun a b => Matrix.trace_mul_comm a b)
        (by rw [mul_adjugate, (hdetL _).self_of_nhds, one_smul])]
      rfl
    · rfl
  have hedge : ∑ j ∈ Finset.range (4 * g), tripleForm matrixTrace
      (prefixLog σ (j + 1) x u - prefixLog σ j x u) (prefixLog σ (j + 1) x v - prefixLog σ j x v)
      (prefixLog σ (j + 1) x w - prefixLog σ j x w) = 0 := by
    rw [← hlen, ← Fin.sum_univ_eq_sum_range (fun j => tripleForm matrixTrace
      (prefixLog σ (j + 1) x u - prefixLog σ j x u) (prefixLog σ (j + 1) x v - prefixLog σ j x v)
      (prefixLog σ (j + 1) x w - prefixLog σ j x w)),
      ← letterSum_eq_zero (mk_surfaceWord g ▸ surfaceRelator_mem_commutator g) T,
      letterSum_eq_sum_map, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlet j j.2, hlet j j.2, hlet j j.2,
      tripleForm_conj matrixTrace (fun a b => Matrix.trace_mul_comm a b)
        (by rw [adjugate_mul, (hdet j).self_of_nhds, one_smul])]
    exact hT _
  have hlast : ∀ c, prefixLog σ (4 * g) x c = 0 := logDeriv'_eq_zero_of_eventuallyEq (M := -1)
    (h.mono fun y hy => (relatorPrefix_last (σ y)).trans hy.2)
  have hfirst : ∀ c, prefixLog σ 0 x c = 0 := logDeriv'_eq_zero_of_eventuallyEq (M := 1)
    (Eventually.of_forall fun y => by rw [familyPrefix_eq]; rfl)
  have happ : ∀ a b c, fderiv ℂ (fun y => twistedSurfaceForm σ y a b) x c =
      (1 / 2 : ℂ) * fderiv ℂ (fun y => ∑ j ∈ Finset.range (4 * g), edgeForm matrixTrace
        (prefixLog σ j y a) (prefixLog σ j y b) (prefixLog σ (j + 1) y a)
        (prefixLog σ (j + 1) y b)) x c := fun a b c => by
    have h1 : (fun y => twistedSurfaceForm σ y a b) =ᶠ[𝓝 x] (1 / 2 : ℂ) • fun y =>
        ∑ j ∈ Finset.range (4 * g), edgeForm matrixTrace (prefixLog σ j y a) (prefixLog σ j y b)
          (prefixLog σ (j + 1) y a) (prefixLog σ (j + 1) y b) := by
      filter_upwards [hσ.eventually_analyticAt] with y hy
      exact twistedSurfaceForm_eq_sum hy.differentiableAt a b
    rw [h1.fderiv_eq, fderiv_const_smul_field]
    rfl
  have hk : matrixTrace.toContinuousLinearMap.toLinearMap = matrixTrace :=
    LinearMap.coe_toContinuousLinearMap _
  have h0 : tripleForm matrixTrace 0 0 0 = 0 := by simp [tripleForm]
  simp only [hk] at key
  have hl : tripleForm matrixTrace (prefixLog σ (4 * g) x u) (prefixLog σ (4 * g) x v)
      (prefixLog σ (4 * g) x w) = 0 := by rw [hlast, hlast, hlast, h0]
  have hf : tripleForm matrixTrace (prefixLog σ 0 x u) (prefixLog σ 0 x v)
      (prefixLog σ 0 x w) = 0 := by rw [hfirst, hfirst, hfirst, h0]
  have key' := key.trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) hedge hl) hf)
  rw [happ, happ, happ]
  linear_combination (1 / 2 : ℂ) * key'

end FurtherTheory.LagrangianFloer

end
