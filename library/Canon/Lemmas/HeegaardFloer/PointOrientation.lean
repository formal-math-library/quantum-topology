/-
The coherent system of orientations in dimension zero.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Orientations in dimension zero

On the sections of the zero bundle a framing is an invertible square matrix.  The sign of its
determinant is a coherent system of orientations for any paths and subsets of a space of dimension
zero, as the symmetric product of no circles is.

## Main definitions

* `HeegaardFloer.PointOrientation.pointOrientation`: the system.

## Main results

* `HeegaardFloer.PointOrientation.exists_isFraming_zeroDim`: on a one-point space some operator
  over the constant disk from a point to itself has a framing.
-/

namespace HeegaardFloer.PointOrientation

open scoped Manifold ContDiff
open Set SingularInstanton

noncomputable section

/-- The operator on the sections of the zero bundle. -/
def nullOperator : (ℝ × ℝ → Fin 0 → ℂ) → ℝ × ℝ → Fin 0 → ℂ := fun _ => 0

theorem stripTargets_zero : stripTargets 0 = univ := by
  refine eq_univ_of_forall fun f => ?_
  obtain rfl : f = 0 := Subsingleton.elim _ _
  exact ⟨fun _ _ => rfl, contDiffOn_const, fun n => ⟨1, one_pos, 0, fun p _ => by
    rw [Pi.zero_def, iteratedFDerivWithin_fun_zero]; simp⟩⟩

theorem stripSections_zero : stripSections 0 = univ :=
  eq_univ_of_forall fun _ => ⟨stripTargets_zero ▸ mem_univ _, fun _ => ⟨fun k => k.elim0,
    fun k => k.elim0⟩⟩

theorem eq_zero_form {q : (ℝ × ℝ → Fin 0 → ℂ) → ℝ} (hq : q ∈ stripForms 0) (ξ) : q ξ = 0 := by
  obtain ⟨p, ℓ, -, rfl⟩ := hq
  obtain rfl : ξ = 0 := Subsingleton.elim _ _
  exact map_zero ℓ

/-- The empty border. -/
def emptyBorder : StripBorder 0 :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

theorem isLinearMap_nullOperator :
    IsLinearMap ℝ fun u : (⊤ : Submodule ℝ (ℝ × ℝ → Fin 0 → ℂ)) => nullOperator u :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- A framing in dimension zero is a border whose matrix gives a bijection. -/
theorem isFraming_iff (b : StripBorder 0) :
    b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) ↔
      (∀ i, (fun u => b.Q u i) ∈ stripForms 0) ∧ Function.Bijective b.M.mulVec := by
  constructor
  · rintro ⟨-, hQ, -, -, h⟩
    refine ⟨hQ, ⟨fun p q hpq => ?_, fun y => ?_⟩⟩
    · obtain ⟨x, -, hu⟩ := h 0 (stripTargets_zero ▸ mem_univ _) (b.M.mulVec p)
      have key : ∀ r, b.M.mulVec r = b.M.mulVec p → ((0, r) : _ × _) = x := fun r hr =>
        hu _ ⟨stripSections_zero ▸ mem_univ _, Prod.ext (Subsingleton.elim _ _) (funext fun i => by
          simp [Border.extend, hr, eq_zero_form (hQ i)])⟩
      exact (Prod.ext_iff.1 ((key p rfl).trans (key q hpq.symm).symm)).2
    · obtain ⟨x, ⟨-, hx⟩, -⟩ := h 0 (stripTargets_zero ▸ mem_univ _) y
      refine ⟨x.2, funext fun i => ?_⟩
      have := congrFun (Prod.ext_iff.1 hx).2 i
      simpa [Border.extend, eq_zero_form (hQ i)] using this
  · rintro ⟨hQ, hM⟩
    refine ⟨fun _ => stripTargets_zero ▸ mem_univ _, hQ, fun u _ v _ => funext fun i => ?_,
      fun c u _ => funext fun i => ?_, fun f _ y => ?_⟩
    · simp [eq_zero_form (hQ i)]
    · simp [eq_zero_form (hQ i)]
    · obtain ⟨p, hp⟩ := hM.2 y
      refine ⟨(0, p), ⟨stripSections_zero ▸ mem_univ _, Prod.ext (Subsingleton.elim _ _)
        (funext fun i => ?_)⟩, fun x hx => Prod.ext (Subsingleton.elim _ _) (hM.1 ?_)⟩
      · simp [Border.extend, eq_zero_form (hQ i), hp]
      · refine funext fun i => ?_
        have := congrFun (Prod.ext_iff.1 hx.2).2 i
        rw [hp]
        simpa [Border.extend, eq_zero_form (hQ i)] using this

/-- The number of unknowns of a framing in dimension zero is its number of equations. -/
theorem m_eq_n {b : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    b.m = b.n := by
  have := LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective b.M.mulVecLin ((isFraming_iff b).1 hb).2)
  simpa using this

theorem isFraming_empty :
    emptyBorder.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) :=
  (isFraming_iff _).2 ⟨fun i => i.elim0, ⟨fun _ _ _ => funext fun i => i.elim0,
    fun _ => ⟨Fin.elim0, funext fun i => i.elim0⟩⟩⟩

/-- The sign of a border in dimension zero. -/
def nullSign (b : StripBorder 0) : ℤ :=
  relSign nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) emptyBorder b

theorem linear_sections :
    ∃ E F : Submodule ℝ (ℝ × ℝ → Fin 0 → ℂ), (E : Set _) = stripSections 0 ∧
      (F : Set _) = stripTargets 0 ∧ IsLinearMap ℝ fun u : E => nullOperator u :=
  ⟨⊤, ⊤, stripSections_zero.symm, stripTargets_zero.symm, isLinearMap_nullOperator⟩

theorem relSign_self_null {b : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    relSign nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) b b = 1 :=
  relSign_self hb (stripSections_zero ▸ mem_univ _) (stripTargets_zero ▸ mem_univ _) rfl

theorem isUnit_nullSign {b : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    nullSign b = 1 ∨ nullSign b = -1 := by
  obtain ⟨E, F, hE, hF, hl⟩ := linear_sections
  rw [nullSign, ← hE, ← hF]
  exact Int.isUnit_iff.1 (isUnit_relSign hl (hE ▸ hF ▸ isFraming_empty) (hE ▸ hF ▸ hb))

theorem nullSign_mul_relSign {b b' : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0))
    (hb' : b'.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    nullSign b' =
      nullSign b * relSign nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) b b' := by
  obtain ⟨E, F, hE, hF, hl⟩ := linear_sections
  have h1 := m_eq_n hb
  have h2 := m_eq_n hb'
  rw [nullSign, nullSign, ← hE, ← hF]
  exact (relSign_mul (f := emptyBorder) (g := b) hl (hE ▸ hF ▸ isFraming_empty) (hE ▸ hF ▸ hb)
    (hE ▸ hF ▸ hb') (show 0 + b.m = b.n + 0 by omega) (by omega)).symm

theorem transportSign_null {b b' : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    TransportSign (fun _ => nullOperator) (stripSections 0) (stripTargets 0) (stripForms 0) b b'
      (relSign nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) b b') := by
  obtain ⟨E, F, hE, hF, hl⟩ := linear_sections
  refine ⟨fun _ _ => ⟨⟨E, hE, hl⟩, F, hF⟩, 0, ![0, 1], fun _ => b, rfl, rfl,
    fun i j h => ?_, fun _ _ _ => hb, fun _ _ _ _ => ⟨continuousOn_const, fun _ _ =>
      continuousOn_const⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · simp [relSign_self_null hb]

open Matrix in
/-- The comparison of a framing with the empty one is the sign of the determinant of its
matrix. -/
theorem nullSign_eq_sign_det {k : ℕ} (ψ : Fin k → ℝ × ℝ → Fin 0 → ℂ)
    (Q : (ℝ × ℝ → Fin 0 → ℂ) → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hb : Border.IsFraming (⟨k, k, ψ, Q, A⟩ : StripBorder 0) nullOperator (stripSections 0)
      (stripTargets 0) (stripForms 0)) :
    nullSign ⟨k, k, ψ, Q, A⟩ = (SignType.sign A.det : ℤ) := by
  set b : StripBorder 0 := ⟨k, k, ψ, Q, A⟩
  obtain ⟨E, F, hE, hF, hl⟩ := linear_sections
  obtain ⟨hQ, hA⟩ := (isFraming_iff b).1 hb
  have hU : IsUnit A := mulVec_injective_iff_isUnit.1 hA.1
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hU
  rw [nullSign, ← hE, ← hF, relSign_eq hl (hE ▸ hF ▸ isFraming_empty) (hE ▸ hF ▸ hb) (μ := k) (ν := k) (a := k)
    (b := 0) (Nat.zero_add k).symm (Nat.zero_add k).symm rfl rfl]
  congr 1
  have hQe : ∀ u, emptyBorder.padQ k u = 0 := fun u => funext fun i => by
    simp [Border.padQ, emptyBorder, Border.n]
  have hMe : emptyBorder.padM k k = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp [Border.padM, emptyBorder, Border.n, Border.m, Matrix.one_apply, Fin.ext_iff]
  have hMb : b.padM k k = A := by
    ext i j
    simp [Border.padM, b, Border.n, Border.m, Border.M]
  have hQb : ∀ u, b.padQ k u = 0 := fun u => funext fun i => by
    simpa [Border.padQ, b, Border.n] using eq_zero_form (hQ i) u
  have hsol : ∀ w : (ℝ × ℝ → Fin 0 → ℂ) × (Fin k → ℝ),
      (Border.solve nullOperator (E : Set _) (b.padψ k) (b.padQ k) A w).2 = A⁻¹.mulVec w.2 := by
    intro w
    have hx : ∃ x : (ℝ × ℝ → Fin 0 → ℂ) × (Fin k → ℝ), x.1 ∈ (E : Set _) ∧
        Border.extend nullOperator (b.padψ k) (b.padQ k) A x = w :=
      ⟨(0, A⁻¹.mulVec w.2), hE ▸ stripSections_zero ▸ mem_univ _, Prod.ext (Subsingleton.elim _ _)
        (by simp [Border.extend, hQb, mulVec_mulVec, mul_nonsing_inv A hdet])⟩
    have hz : Border.extend nullOperator (b.padψ k) (b.padQ k) A
        (Border.solve nullOperator (E : Set _) (b.padψ k) (b.padQ k) A w) = w :=
      (Classical.epsilon_spec hx).2
    conv_rhs => rw [← hz]
    simp [Border.extend, hQb, mulVec_mulVec, nonsing_inv_mul A hdet]
  have hcm : Border.compMatrix nullOperator (E : Set _) (emptyBorder.padψ k) (b.padψ k)
      (emptyBorder.padQ k) (b.padQ k) 1 A = fromBlocks 1 A⁻¹ 0 A⁻¹ := by
    ext (l | l) (j | j)
    · simp [Border.compMatrix, hsol, Matrix.one_apply]
    · simp [Border.compMatrix, hsol, mulVec_single, Matrix.one_apply]
    · simp [Border.compMatrix, hsol, hQe, hQb]
    · simp [Border.compMatrix, hsol, hQe, hQb, sub_mul, mul_nonsing_inv A hdet, Matrix.one_apply]
  rw [hMe, hMb, hcm, det_fromBlocks_zero₂₁, det_one, one_mul, det_nonsing_inv]
  rcases lt_or_gt_of_ne hdet.ne_zero with h | h
  · rw [sign_neg h, sign_neg (by simpa using inv_lt_zero.2 h)]
  · rw [sign_pos h, sign_pos (by simpa using inv_pos.2 h)]

theorem nullSign_append {b b' : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0))
    (hb' : b'.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    (b.append b').IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) ∧
      nullSign (b.append b') = nullSign b * nullSign b' := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  obtain ⟨m', n', ψ', Q', A'⟩ := b'
  obtain rfl : m = n := m_eq_n hb
  obtain rfl : m' = n' := m_eq_n hb'
  obtain ⟨hQ, hA⟩ := (isFraming_iff _).1 hb
  obtain ⟨hQ', hA'⟩ := (isFraming_iff _).1 hb'
  have hM : (Border.append (⟨m, m, ψ, Q, A⟩ : StripBorder 0) ⟨m', m', ψ', Q', A'⟩).M =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 A') := by
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [Border.append, Border.M]
  have hdet : (Border.append (⟨m, m, ψ, Q, A⟩ : StripBorder 0) ⟨m', m', ψ', Q', A'⟩).M.det =
      A.det * A'.det := by
    rw [hM]
    exact (Matrix.det_reindex_self _ _).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)
  have hne : IsUnit (A.det * A'.det) :=
    ((Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 hA.1)).mul
      ((Matrix.isUnit_iff_isUnit_det A').1 (Matrix.mulVec_injective_iff_isUnit.1 hA'.1))
  have hf : (Border.append (⟨m, m, ψ, Q, A⟩ : StripBorder 0) ⟨m', m', ψ', Q', A'⟩).IsFraming
      nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) := by
    refine (isFraming_iff _).2 ⟨fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [Border.append, Border.Q] using hQ i
      · simpa [Border.append, Border.Q] using hQ' i
    · have hu := (Matrix.isUnit_iff_isUnit_det _).2 (hdet ▸ hne)
      exact ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩
  refine ⟨hf, ?_⟩
  rw [nullSign_eq_sign_det _ _ A hb, nullSign_eq_sign_det _ _ A' hb']
  refine (nullSign_eq_sign_det _ _ _ hf).trans ?_
  have := congrArg (fun x : ℝ => (SignType.sign x : ℤ)) hdet
  refine this.trans ?_
  simp [sign_mul]

section Example

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X))
  (Tα Tβ : Set X)

omit [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] in
theorem operator_eq (r : StripRep 0 X) (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X) :
    r.operator J = nullOperator :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

theorem transport_eq (b : StripBorder 0) (e e' : (ℝ × ℝ → Fin 0 → ℂ) → ℝ × ℝ → Fin 0 → ℂ) :
    b.transport e e' = b := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have h1 : (fun j => e (ψ j)) = ψ := funext fun _ => Subsingleton.elim _ _
  have h2 : (fun u => Q (e' u)) = Q := funext fun u => congrArg Q (Subsingleton.elim _ _)
  show (⟨m, n, fun j => e (ψ j), fun u => Q (e' u), A⟩ : StripBorder 0) = ⟨m, n, ψ, Q, A⟩
  rw [h1, h2]

/-- In dimension zero no sphere is spliced in, and a border and its sum with no sphere have one
sign. -/
theorem nullSign_sphereSum {n : ℕ} {b : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0))
    (M : ℝ × ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin 0 → ℂ) →L[ℝ] ℂ) (hv : ∀ k, Function.Surjective (v k))
    (Q : (ℝ × ℝ → Fin 0 → ℂ) → Fin b.n → ℝ) (hQ : ∀ ξ, Q ξ = b.Q ξ) :
    nullSign (StripRep.sphereSumBorder b M Q p v) = nullSign b := by
  obtain rfl : n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact h
    · obtain ⟨a, ha⟩ := hv ⟨0, h⟩ 1
      exact absurd ((map_zero (v ⟨0, h⟩)).symm.trans (Subsingleton.elim (0 : Fin 0 → ℂ) a ▸ ha))
        zero_ne_one
  obtain rfl : Q = b.Q := funext hQ
  have h1 : (⟨b.m, b.n, fun j q => M q (b.ψ j q), b.Q, b.M⟩ : StripBorder 0) = b :=
    transport_eq b (fun f q => M q (f q)) id
  have h2 : ∀ c : StripBorder 0, c.m = 0 → c.n = 0 → c = emptyBorder := by
    rintro ⟨m, k, ψ, Q', A⟩ (rfl : m = 0) (rfl : k = 0)
    rw [show ψ = Fin.elim0 from Subsingleton.elim _ _, show Q' = fun _ => Fin.elim0 from
      Subsingleton.elim _ _, show A = 0 from Subsingleton.elim _ _]
    rfl
  rw [StripRep.sphereSumBorder, h1, h2 (Border.ofComplex id 0 0 _ _ _) rfl rfl]
  refine (nullSign_append hb isFraming_empty).2.trans ?_
  rw [show nullSign emptyBorder = 1 from relSign_self_null isFraming_empty, mul_one]

/-- In dimension zero the signs of determinants form a coherent system of orientations. -/
def pointOrientation : CoherentOrientation 𝒥 Tα Tβ where
  sign _ _ _ _ _ b := nullSign b
  sign_eq_one_or _ _ _ J r b _ _ hb := isUnit_nullSign (operator_eq r J ▸ hb)
  sign_mul_relSign _ _ _ J r b b' _ _ hb hb' := by
    rw [operator_eq]
    exact nullSign_mul_relSign (operator_eq r J ▸ hb) (operator_eq r J ▸ hb')
  sign_transport _ _ _ J r b b' σ _ _ _ hb hb' h := by
    rw [operator_eq] at hb hb'
    have h' : TransportSign (fun _ => nullOperator) (stripSections 0) (stripTargets 0)
        (stripForms 0) b b' σ := by
      convert h using 2
    rw [nullSign_mul_relSign hb hb', TransportSign.eq_sign h' (transportSign_null hb), mul_comm]
  sign_reframe _ _ _ _ _ _ _ _ _ _ _ _ _ := by rw [transport_eq]
  sign_glue _ _ _ _ _ J r r' b b' _ _ _ _ _ _ _ hb hb' := by
    refine ⟨0, fun T _ ψ _ => ?_⟩
    rw [transport_eq, transport_eq]
    exact (nullSign_append (operator_eq r J ▸ hb) (operator_eq r' J ▸ hb')).2
  sign_sphereSum _ _ _ _ J r _ b _ M p v Q _ _ _ h hQ hb _ :=
    nullSign_sphereSum (operator_eq r J ▸ hb) M p v h.surjective Q fun ξ => by
      have := hQ ξ (stripSections_zero ▸ mem_univ _)
      rwa [Subsingleton.elim (fun q => M q (ξ q)) ξ] at this

/-- No orbit of disks has a sign in dimension zero: a rigid disk has a velocity. -/
theorem not_hasDiskSign (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ) : ¬ o.HasDiskSign J φ O ε := by
  rintro ⟨-, -, u, -, r, b, -, -, -, -, hn, ⟨-, hQ, -⟩, ⟨v, -, -, hv⟩, -⟩
  have := hv ⟨0, by omega⟩
  rw [eq_zero_form (hQ ⟨0, by omega⟩) v] at this
  exact lt_irrefl _ this

end Example

/-- Maps to a zero space converge at every end. -/
theorem convergesAtEnd_subsingleton {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Subsingleton F] (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ) : ConvergesAtEnd f l σ :=
  fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by
    rw [show (fun q : ℝ × ℝ => f q - l q.1) = 0 from funext fun _ => Subsingleton.elim _ _,
      Pi.zero_def, iteratedFDerivWithin_fun_zero]
    simp⟩

/-- In dimension zero, some operator over the constant disk has a framing. -/
theorem exists_isFraming_zeroDim {d : ℕ} (hd : d = 0) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Subsingleton X]
    {Tα Tβ : Set X} (x : ↥(Tα ∩ Tβ)) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    ∃ (φ : WhitneyClass Tα Tβ (x : X) x) (r : StripRep d X) (b : StripBorder d),
      r.IsOver φ ∧ b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)
        := by
  subst hd
  have hT : ∀ q, q ∈ Tα ∧ q ∈ Tβ := fun q => Subsingleton.elim (x : X) q ▸ x.2
  let u : C(Metric.closedBall (0 : ℂ) 1, X) := ContinuousMap.const _ (x : X)
  have hu : IsWhitneyDisk Tα Tβ (x : X) x u :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => (hT _).1, fun _ _ _ => (hT _).2⟩
  let r : StripRep 0 X := (fun _ => (x : X), 0, 0, 0)
  refine ⟨Quot.mk _ ⟨u, hu⟩, r, emptyBorder, ?_, ?_⟩
  · have hv : ∀ T : Set X, (x : X) ∈ T → tangentVectors (d := 0) T (x : X) = univ := fun T hq =>
      eq_univ_of_forall fun v => ⟨fun _ => (x : X), contMDiff_const, by simp [hq], rfl,
        Subsingleton.elim _ _⟩
    have hi : ∀ A : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), A '' realVectors 0 = univ := fun A =>
      eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
    have he : ∀ σ, r.HasEnd (x : X) σ := fun σ =>
      ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
        ⟨0, fun _ _ _ => mem_extChartAt_source (x : X)⟩,
        convergesAtEnd_subsingleton _ _ σ,
        convergesAtEnd_subsingleton _ _ σ,
        convergesAtEnd_subsingleton _ _ σ⟩
    refine ⟨⟨u, hu, rfl, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, ?_,
      fun t => ⟨(hi _).trans (hv _ (hT _).1).symm, (hi _).trans (hv _ (hT _).2).symm⟩, he _, he _⟩
    · exact contMDiffOn_const.congr fun a _ =>
        show _ = (⟨(x : X), 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) X) from
          Bundle.TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))
    · exact contDiffOn_const.congr fun a _ => show _ = (0 : _ →L[ℝ] _) from Subsingleton.elim _ _
  · rw [operator_eq]
    exact isFraming_empty

/-- In dimension zero every path is nearly symmetric for any data. -/
theorem isNearlySymmetricPathFor_zeroDim {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} (hd : d = 0) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Subsingleton X]
    (q : (Fin d → S) → X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : IsNearlySymmetricPathFor q V g J := by
  subst hd
  exact ⟨PointModel.isAlmostComplexPath J, fun _ _ _ _ v => Subsingleton.elim (α := Fin 0 → ℂ) _ _,
    fun _ _ _ _ v w hv => (hv (Subsingleton.elim (α := Fin 0 → ℂ) _ _)).elim⟩

/-- In dimension zero there is a coherent system of orientations. -/
theorem nonempty_coherentOrientation_zeroDim {d : ℕ} (hd : d = 0) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (Tα Tβ : Set X) :
    Nonempty (CoherentOrientation 𝒥 Tα Tβ) := by
  subst hd
  exact ⟨pointOrientation 𝒥 Tα Tβ⟩

/-- In dimension zero no orbit of disks is counted. -/
theorem signedCount_zeroDim {d : ℕ} (hd : d = 0) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (x y : ↥(Tα ∩ Tβ)) (P : WhitneyClass Tα Tβ (x : X) y → Prop) :
    o.signedCount J x y P = 0 := by
  subst hd
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · refine finsum_eq_zero_of_forall_eq_zero fun O => ?_
    simp [CoherentOrientation.diskSign, not_hasDiskSign]
  · rfl

end

end HeegaardFloer.PointOrientation
