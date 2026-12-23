/-
On the ends of a cobordism the operators that orient its solutions are those of the Floer complexes
of the ends.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.CobordismLinear
import Canon.Lemmas.InstantonFloer.EndOperator

/-!
# The operators of a cobordism on its ends

Where the metric of a cobordism is a product `dt² + g` and its almost complex structure is that of
a vector field `v`, the deformed operator `D^s_A` of a path `A` of connections is the operator
`d/dt + K^s_{A(t)}` of the Floer complex of the end, and both act on the same weighted spaces.  Only
the values over the open complement `V` of the singular set enter.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SingularInstanton

namespace EndFraming

variable {V : Set ℍ[ℝ]} (hV : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V})
  (hV1 : ∀ x ∈ V, ‖x‖ = 1) {g : Gram} (hs : ∀ x ∈ V, (g x).IsSymm)
  (hg : ∀ x ∈ V, 0 < (g x).det) {G : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
  (hG : ∀ x ∈ V, G x = productGram (g x))

/-- A field of matrices applied to the restriction of a pair is the restriction of the field
applied to the pair. -/
theorem applyMatrix_restrict (M : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (V : Set ℍ[ℝ]) (u : Pair) :
    applyMatrix M (restrict V u) = restrict V (applyMatrix M u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ V <;> simp [applyMatrix, restrict, hx]

include hV hV1 hs hg hG in
/-- Over an open set where the metric is `dt² + g` and the almost complex structure is that of the
vector field `v`, the deformed operator of a path `A` of connections is the operator
`d/dt + K^s_{A(t)}` of the Floer complex of the end, on sections that vanish off the set and are
differentiable in the time. -/
theorem deformedOperator_path {f : Form → ℝ} {A : ℝ → Form}
    {v : Fin 3 → ℍ[ℝ] → ℝ} {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ∀ w : Pair, restrict V (applyMatrix (fun x => -(J x).transpose) w) =
      restrict V (complexStructure g v w))
    (hJ2 : ∀ x ∈ V, J x * J x = -1)
    (s : ℝ → ℝ) (u : PairPath) (hu0 : ∀ t, restrict V (u t) = u t)
    (hf : ∀ r, ∀ x ∈ V, ∀ a,
      DifferentiableAt ℝ (fun s : ℝ => variation V f (A r + s • (u r).2) a x) 0 ∧
        DifferentiableAt ℝ
          (fun s : ℝ => variation V f (A r + s • (complexStructure g v (u r)).2) a x) 0)
    (hd : ∀ t, ∀ x ∈ V, DifferentiableAt ℝ (fun r => (u r).1 x) t ∧
      ∀ a, DifferentiableAt ℝ (fun r => (u r).2 a x) t) :
    deformedOperator (fun _ => V) (fun _ => G) (fun _ B => starTwo g (variation V f B))
        (fun _ => J) (fun r => (0, A r)) s u =
      transitionOperator V g f v A s u := by
  let I : Pair → Pair := applyMatrix fun x => -(J x).transpose
  have hIu : oneFormStructure (fun _ => J) u = fun r => complexStructure g v (u r) := by
    funext r
    show I (u r) = complexStructure g v (u r)
    rw [← hu0 r, show I (restrict V (u r)) = _ from applyMatrix_restrict _ _ _, hJ]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ V <;> simp [complexStructure, starTwo, restrict, hx]
  funext t
  have hT : timeDeriv (fun r => complexStructure g v (u r)) t =
      complexStructure g v (timeDeriv u t) := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ V
    · have h1 := (hd t x hx).1
      have h2 := (hd t x hx).2
      simp (disch := fun_prop) [timeDeriv, complexStructure, starTwo, Fin.sum_univ_three,
        deriv_fun_add, deriv_fun_const_smul_field, deriv.fun_neg]
    · have h0 : ∀ r, (u r).1 x = 0 ∧ ∀ a, (u r).2 a x = 0 := fun r => by
        rw [← hu0 r]
        simp [restrict, hx]
      simp [timeDeriv, complexStructure, h0]
    · have h1 := (hd t x hx).1
      have h2 := (hd t x hx).2
      simp (disch := fun_prop) [timeDeriv, complexStructure, starTwo, Fin.sum_univ_three,
        deriv_fun_add, deriv_fun_sub, deriv_fun_const_smul_field]
    · have h0 : ∀ r, (u r).1 x = 0 ∧ ∀ a, (u r).2 a x = 0 := fun r => by
        rw [← hu0 r]
        simp [restrict, hx]
      simp [timeDeriv, complexStructure, starTwo, h0]
  have hadd : ∀ w w', I (w + w') = I w + I w' := fun w w' => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [I, applyMatrix, Fin.sum_univ_three, smul_add] <;> abel
  have hII : ∀ w, restrict V (I (I w)) = restrict V (-w) := fun w => by
    have hc : I (I w) = applyMatrix
        (fun x => (-(J x).transpose) * -(J x).transpose) w := by
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [I, applyMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
          smul_add, add_smul, smul_smul] <;> module
    rw [hc]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ V <;>
      simp [restrict, applyMatrix, hx, ← Matrix.transpose_mul, hJ2 x, Matrix.one_apply,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have hN : ∀ w : Pair, applyMatrix (fun x => symbolMatrix (G x) * -(J x).transpose *
      (symbolMatrix (G x))⁻¹) (restrict V w) = restrict V (I w) := fun w => by
    have h1 : ∀ x ∈ V, symbolMatrix (G x) = 1 := fun x hx => by
      rw [hG x hx]
      exact (inv_det_symbol_productGram (isUnit_iff_ne_zero.mpr (hg x hx).ne')).2.2
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ V <;> simp [I, restrict, applyMatrix, hx, h1 x]
  have hIr : ∀ w, restrict V (I w) = I (restrict V w) := fun w => (applyMatrix_restrict _ _ _).symm
  have hIX : ∀ a b, restrict V (I (complexStructure g v a + b)) =
      -restrict V a + restrict V (complexStructure g v b) := fun a b => by
    have ha : restrict V (I (complexStructure g v a)) = -restrict V a := by
      rw [hIr, ← hJ, ← hIr]
      show restrict V (I (I a)) = _
      rw [hII]
      refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
        by_cases hx : x ∈ V <;> simp [restrict, hx]
    rw [hadd, ← ha, ← hJ b]
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ V <;> simp [I, restrict, hx]
  simp only [deformedOperator, valueStructure, hIu,
    cobordismOperator_path hV hV1 hs hg hG A u fun r x hx a => (hf r x hx a).1,
    cobordismOperator_path hV hV1 hs hg hG A (fun r => complexStructure g v (u r))
      fun r x hx a => (hf r x hx a).2, hN, hT, hIX, transitionOperator]
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ V <;> simp [restrict, hx] <;> module

/-- The weighted spaces over the cylinder with the metric `dt² + g` are those of the Floer complex
of the end. -/
theorem isEquivalent_cobordismSpaces (hp : ∀ x ∈ V, (g x).PosDef)
    (hG : ∀ x ∈ V, G x = productGram (g x)) :
    (cobordismSpaces (fun _ => V) fun _ => G).IsEquivalent (cylinderData V g) :=
  isEquivalent_productGram hp hG

/-- The values of the linearised operators vanish off the open set. -/
theorem valueAt_cobordismOperator {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form}
    {A u : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hp : toQuaternion p.2 ∉ W p.1) :
    valueAt (cobordismOperator W G P A u) p = 0 := by
  refine Prod.ext ?_ (funext fun a => ?_) <;> simp [valueAt, cobordismOperator, restrict, hp]

/-- The values of the deformed operators vanish off the open set. -/
theorem valueAt_deformedOperator {W : ℝ → Set ℍ[ℝ]} {G J : Gram4} {P : ℝ → Form → Form}
    {A : PairPath} {s : ℝ → ℝ} {u : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hp : toQuaternion p.2 ∉ W p.1) : valueAt (deformedOperator W G P J A s u) p = 0 := by
  refine Prod.ext ?_ (funext fun a => ?_) <;>
    simp [valueAt, deformedOperator, valueStructure, applyMatrix, cobordismOperator, restrict, hp]

section Test

variable (hp : ∀ x ∈ V, (g x).PosDef) {f : Form → ℝ} {A : ℝ → Form} {v : Fin 3 → ℍ[ℝ] → ℝ}
  {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
  (hJ : ∀ w : Pair, restrict V (applyMatrix (fun x => -(J x).transpose) w) =
    restrict V (complexStructure g v w))
  (hJ2 : ∀ x ∈ V, J x * J x = -1)
  (hf : ∀ u ∈ (cylinderData V g).testSections, ∀ r, ∀ x ∈ V, ∀ a,
    DifferentiableAt ℝ (fun s : ℝ => variation V f (A r + s • (u r).2) a x) 0 ∧
      DifferentiableAt ℝ
        (fun s : ℝ => variation V f (A r + s • (complexStructure g v (u r)).2) a x) 0)
  (s : ℝ → ℝ)

include hV hV1 hs hG hp hJ hJ2 hf

/-- On smooth sections with compact support the deformed operator of a path `A` of connections over
the cylinder is the operator `d/dt + K^s_{A(t)}` of the Floer complex, for a function `f` with a
second variation along these sections. -/
theorem deformedOperator_eq {u : PairPath} (hu : u ∈ (cylinderData V g).testSections) :
    deformedOperator (fun _ => V) (fun _ => G) (fun _ B => starTwo g (variation V f B))
        (fun _ => J) (fun r => (0, A r)) s u =
      transitionOperator V g f v A s u := by
  have h0 : ∀ t, ∀ x ∉ V, (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx => by
    obtain ⟨-, -, -, K, -, hK, h0⟩ := hu
    exact h0 t x fun h => hx (hK _ h)
  have hne : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V} ⊆ {p | p.2 ≠ 0} := fun p hp' h => by
    have := hV1 _ hp'
    simp [h] at this
  refine deformedOperator_path hV hV1 hs (fun x hx => (hp x hx).det_pos) hG hJ hJ2 s u
    (fun t => ?_) (hf u hu) fun t x hx => ⟨?_, fun a => ?_⟩
  · refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ V <;> simp [restrict, hx, h0 t x]
  · exact (differentiableAt_time_frame (W := fun _ => V) (f := fun r => (u r).1) hV (fun _ => hV1)
      (hu.1.mono hne) hx).1
  · exact (differentiableAt_time_frame (W := fun _ => V) (f := fun r => (u r).2 a) hV
      (fun _ => hV1) ((hu.2.1 a).mono hne) hx).1

/-- A border frames the deformed operator of a path `A` of connections over the cylinder exactly
when it frames the operator `d/dt + K^s_{A(t)}` of the Floer complex, for a function `f` with a
second variation along the smooth sections with compact support. -/
theorem isFraming_deformedOperator_iff (b : Border PairPath PairPath) :
    (cobordismSpaces (fun _ => V) fun _ => G).IsFraming
        (deformedOperator (fun _ => V) (fun _ => G) (fun _ B => starTwo g (variation V f B))
          (fun _ => J) (fun r => (0, A r)) s) b ↔
      (cylinderData V g).IsFraming (transitionOperator V g f v A s) b :=
  (isEquivalent_cobordismSpaces hp hG).isFraming_iff
    (fun _ => deformedOperator_eq hV hV1 hs hG hp hJ hJ2 hf s)
    (fun _ _ _ => valueAt_deformedOperator) b

end Test

end EndFraming

end SingularInstanton
