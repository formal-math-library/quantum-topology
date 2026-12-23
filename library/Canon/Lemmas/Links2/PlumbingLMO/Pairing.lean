import Canon.GPPV.SurgerySum
import Canon.Lemmas.Aarhus.ForestPairing
import Canon.Lemmas.Aarhus.SurgeryPairing
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.BlowUp
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation
import Canon.Lemmas.Jacobi.WheelsPairing.Lens
import Canon.Lemmas.Jacobi.WheelsPairing.RankOne

/-!
# The Gaussian integral of products of wheels elements

A colour that is joined to one other colour by a strut of weight `±1` and carries one wheels element
can be integrated out. This is the step of a blow-down. For one colour the integral is a pairing of
two wheels elements.

## Main results

* `Published2.PlumbingLMO.pairingSeries_leaf`: a leaf of framing `±1`.
* `Published2.PlumbingLMO.pairingSeries_one_colour`: two wheels elements of one colour.
-/

noncomputable section

namespace Published2.PlumbingLMO

open Jacobi Jacobi.GaussianParts GradedCompletion Matrix

variable {s : ℕ}

/-- The wheels element at a colour, with every diagram multiplied by one. -/
theorem scaledWheelsColour_sign {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (c : Colour s) :
    scaledWheelsColour ε c = wheelsColour ℂ c := by
  have h : scaledWheelsColour (1 : ℂ) c = wheelsColour ℂ c := GradedCompletion.ext fun d => by
    rw [component_scaledWheelsColour, one_pow, one_smul]
  rcases hε with rfl | rfl
  · exact h
  · rw [Aarhus.scaledWheelsColour_neg, h]

/-- A renaming of colours in a pairing. -/
theorem pairingSeries_map_recolourHom {t : ℕ} (A : Matrix (Colour t) (Colour t) ℂ)
    (f : Colour s → Colour t) (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s))) :
    pairingSeries A (GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) G) =
      pairingSeries (A.submatrix f f) G := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries, component_pairingSeries]
  simp only [component_map, strutPairing_recolourHom]

/-- The inverse of a matrix with a new row and column that is `ε = ±1` on the diagonal and `1` at
the colour `v`, whose diagonal entry changes by `ε`. -/
def leafInverse (A : Matrix (Colour s) (Colour s) ℂ) (v : Colour s) (ε : ℂ) (x : ℂ) :
    Matrix (Colour (s + 1)) (Colour (s + 1)) ℂ :=
  Matrix.of fun a b => Fin.lastCases (Fin.lastCases x (fun j => -ε * A v j) b)
    (fun i => Fin.lastCases (-ε * A i v) (fun j => A i j) b) a

/-- A leaf of framing `ε = ±1` at the colour `v` with one wheels element, integrated out. -/
theorem pairingSeries_leaf {A : Matrix (Colour s) (Colour s) ℂ} (hA : A.IsSymm) (v : Colour s)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    {R : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (s + 1)))}
    (hR : ∀ d, component _ d R ∈ strutlessPart ℂ {c | c ≠ Fin.last s} d)
    {V : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s))}
    (hV : wheelsColour ℂ v.castSucc * R =
      GradedCompletion.map (recolourHom Fin.castSucc) (recolourHom_mem_degreePart _) V) :
    pairingSeries (leafInverse A v ε (ε + A v v)) (wheelsColour ℂ (Fin.last s) * R) =
      Aarhus.thetaExp (-ε / 48) * pairingSeries A V := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsymm : ∀ x, (leafInverse A v ε x).IsSymm := fun x => Matrix.IsSymm.ext fun a b => by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => simp [leafInverse, hA.apply v j]
    | cast i =>
      induction b using Fin.lastCases with
      | last => simp [leafInverse, hA.apply v i]
      | cast j => simp [leafInverse, hA.apply i j]
  have hlast : Fin.last s ∉ {c : Colour (s + 1) | c ≠ Fin.last s} := fun h => h rfl
  rw [pairingSeries_wheelsColour_mul_self (hsymm _) (hsymm (A v v)) (δ := ε)
      (by simp [leafInverse, add_comm]) (fun c c' h => ?_) hlast hR (Aarhus.thetaExp (-ε / 48))
      (Aarhus.component_thetaExp_neg_div ε),
    pairingSeries_wheelsColour_mul_of_row (hsymm _) (w := v.castSucc) (r := -ε) (fun c => ?_) hlast hR,
    scaledWheelsColour_sign (by rcases hε with rfl | rfl <;> simp), hV, pairingSeries_map_recolourHom]
  · congr 2
    ext i j
    simp [leafInverse]
  · induction c using Fin.lastCases with
    | last =>
      simp only [leafInverse, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      linear_combination (-A v v) * hε2
    | cast j => simp [leafInverse]
  · induction c using Fin.lastCases with
    | last =>
      induction c' using Fin.lastCases with
      | last => simp at h
      | cast j => simp [leafInverse]
    | cast i =>
      induction c' using Fin.lastCases with
      | last => simp [leafInverse]
      | cast j => simp [leafInverse]

/-- Two wheels elements of one colour: the diagonal gives an exponential of `θ`. -/
theorem pairingSeries_one_colour (a : ℂ) :
    pairingSeries (Matrix.of fun _ _ : Colour 1 => a) (wheelsColour ℂ 0 ^ 2) =
      Aarhus.thetaExp (-(2 * a) / 48) * wheelsPairing ℂ a := by
  have hf : wheelsColour ℂ (0 : Colour 1) ^ 2 = GradedCompletion.map
      (recolourHom fun _ : Colour 2 => (0 : Colour 1)) (recolourHom_mem_degreePart _)
      (wheelsColour ℂ (0 : Colour 2) * wheelsColour ℂ (1 : Colour 2)) := by
    rw [map_mul, map_recolourHom_wheelsColour, map_recolourHom_wheelsColour, sq]
  have hsymm : ∀ x y : ℂ, (!![x, a; a, y]).IsSymm := fun x y => Matrix.IsSymm.ext fun i j => by
    fin_cases i <;> fin_cases j <;> rfl
  have h1 := pairingSeries_wheelsColour_mul_self (u := (0 : Colour 2)) (δ := a) (hsymm a a) (hsymm 0 a)
    (by simp) (fun c c' h => by fin_cases c <;> fin_cases c' <;> simp_all)
    (S := {1}) (by simp) (component_wheelsColour_mem (1 : Colour 2)) (Aarhus.thetaExp (-a / 48))
    (Aarhus.component_thetaExp_neg_div a)
  have h2 := pairingSeries_wheelsColour_mul_self (u := (1 : Colour 2)) (δ := a) (hsymm 0 a) (hsymm 0 0)
    (by simp) (fun c c' h => by fin_cases c <;> fin_cases c' <;> simp_all)
    (S := {0}) (by simp) (component_wheelsColour_mem (0 : Colour 2)) (Aarhus.thetaExp (-a / 48))
    (Aarhus.component_thetaExp_neg_div a)
  rw [(Aarhus.commute_coloured (wheelsColour ℂ (1 : Colour 2)) (wheelsColour ℂ (0 : Colour 2))).eq] at h2
  rw [hf, pairingSeries_map_recolourHom,
    show (Matrix.of fun _ _ : Colour 1 => a).submatrix (fun _ : Colour 2 => (0 : Colour 1)) (fun _ => 0) =
      !![a, a; a, a] by ext i j; fin_cases i <;> fin_cases j <;> rfl, h1, h2, ← mul_assoc,
    ← Aarhus.thetaExp_add, ← add_div, ← two_mul, wheelsPairing]
  ring_nf

/-- One wheels element of one colour. -/
theorem pairingSeries_wheelsColour (a : ℂ) :
    pairingSeries (Matrix.of fun _ _ : Colour 1 => a) (wheelsColour ℂ 0) = Aarhus.thetaExp (-a / 48) := by
  have hone : ∀ d, component _ d (1 : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds 1))) ∈
      strutlessPart ℂ ∅ d := fun d => by
    rw [component_one]
    split_ifs with h
    · exact h ▸ one_mem_strutlessPart _
    · exact Submodule.zero_mem _
  have hzero : scaledWheelsColour (0 : ℂ) (0 : Colour 1) = 1 := GradedCompletion.ext fun d => by
    rw [component_scaledWheelsColour, component_one]
    rcases d with - | d
    · rw [pow_zero, one_smul, if_pos rfl, Jacobi.component_zero_wheelsColour]
    · rw [zero_pow d.succ_ne_zero, zero_smul, if_neg d.succ_ne_zero]
  have hsymm : ∀ x : ℂ, (Matrix.of fun _ _ : Colour 1 => x).IsSymm := fun x => rfl
  have h := pairingSeries_wheelsColour_mul_self (u := (0 : Colour 1)) (δ := a) (hsymm a) (hsymm 0) (by simp)
    (fun c c' h => (h.elim (· (Subsingleton.elim _ _)) (· (Subsingleton.elim _ _))).elim) (S := ∅) (by simp) hone
    (Aarhus.thetaExp (-a / 48)) (Aarhus.component_thetaExp_neg_div a)
  rw [pairingSeries_wheelsColour_mul_of_row (hsymm 0) (w := 0) (r := 0) (by simp) (by simp) hone, hzero,
    mul_one, mul_one, Aarhus.pairingSeries_one, mul_one] at h
  exact h

/-- The pairing of two wheels elements has no term of degree one. -/
theorem component_one_wheelsPairing (t : ℂ) :
    component (Space.degreePart ℂ) 1 (wheelsPairing ℂ t) = 0 := by
  rw [component_wheelsPairing, FullOpenSpace.wheelsNorm_of_odd ℂ odd_one, smul_zero]

/-- The exponential of a multiple of `θ` has the multiple as its term of degree one. -/
theorem eq_zero_of_thetaExp {c : ℂ}
    (h : component (Space.degreePart ℂ) 1 (Aarhus.thetaExp c) = 0) : c = 0 := by
  rw [Aarhus.thetaExp, component_exp_ofHomogeneous_one, pow_one, Nat.factorial_one, Nat.cast_one, inv_one,
    map_one, one_smul, smul_eq_zero] at h
  exact h.resolve_right (cls_theta_ne_zero ℂ)

/-! ### One vertex -/

/-- The linking matrix of one vertex. -/
theorem linkingMatrix_singleVertex {R : Type*} [Ring R] (p : ℤ) :
    (Plumbing.singleVertex p).linkingMatrix.map (Int.cast : ℤ → R) = Matrix.of fun _ _ => (p : R) := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [Plumbing.Graph.linkingMatrix, Plumbing.singleVertex]

/-- One vertex has degree zero. -/
theorem degree_singleVertex (p : ℤ) (v : Fin 1) : (Plumbing.singleVertex p).degree v = 0 := by
  simp [Plumbing.Graph.degree, SimpleGraph.neighborSet, Plumbing.singleVertex]

/-- The signature of one vertex. -/
theorem signature_singleVertex (p : ℤ) :
    (((Plumbing.singleVertex p).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia : ℂ) -
      ((Plumbing.singleVertex p).linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia = p.sign := by
  rw [linkingMatrix_singleVertex, show (Matrix.of fun _ _ : Fin 1 => (p : ℝ)) = Matrix.diagonal fun _ => (p : ℝ)
    from by ext i j; rw [Subsingleton.elim i j]; simp, posInertia_diagonal, negInertia_diagonal]
  rcases lt_trichotomy p 0 with h | rfl | h
  · simp [Int.sign_eq_neg_one_of_neg h, h, h.not_gt]
  · simp
  · simp [Int.sign_eq_one_of_pos h, h, h.not_gt]

/-- The Gaussian integral for one vertex. -/
theorem gaussianIntegral_singleVertex {p : ℤ} (hp : p ≠ 0)
    (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds 1))) :
    gaussianIntegral ((Plumbing.singleVertex p).linkingMatrix.map (Int.cast : ℤ → ℂ))
        (quadraticExp ((Plumbing.singleVertex p).linkingMatrix.map (Int.cast : ℤ → ℂ)) * G) =
      pairingSeries (Matrix.of fun _ _ => (p : ℂ)⁻¹) G := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [gaussianIntegral_eq_pairingSeries, gaussianPerturbation_quadraticExp_mul, linkingMatrix_singleVertex,
    Matrix.inv_eq_right_inv (B := Matrix.of fun _ _ => (p : ℂ)⁻¹) (by
      ext i j
      rw [Subsingleton.elim i j]
      simp [Matrix.mul_apply, hpC])]

/-! ### The product over the vertices -/

/-- The product of the squares of the wheels elements and of powers of their inverses. -/
def wheelPowers (f : Fin s → ℕ) : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s)) :=
  (List.ofFn fun v => wheelsColour ℂ v ^ 2 * Ring.inverse (wheelsColour ℂ v) ^ f v).prod

/-- The wheels element at a colour is invertible. -/
theorem isUnit_wheelsColour (c : Colour s) : IsUnit (wheelsColour ℂ c) :=
  ⟨⟨wheelsColour ℂ c, invWheelsColour ℂ c, wheelsColour_mul_invWheelsColour c,
    invWheelsColour_mul_wheelsColour c⟩, rfl⟩

/-- The inverse of the wheels element at a colour. -/
theorem inverse_wheelsColour (c : Colour s) :
    Ring.inverse (wheelsColour ℂ c) = invWheelsColour ℂ c :=
  eq_invWheelsColour (Ring.mul_inverse_cancel _ (isUnit_wheelsColour c))

/-- The product for a graph with a new leaf at `v`. -/
theorem wheelPowers_leaf {f : Fin s → ℕ} {f' : Fin (s + 1) → ℕ} {v : Fin s}
    (hf : ∀ i, f' i.castSucc = f i + if i = v then 1 else 0) (hlast : f' (Fin.last s) = 1) :
    wheelPowers f' = wheelsColour ℂ (Fin.last s) * (invWheelsColour ℂ v.castSucc *
      GradedCompletion.map (recolourHom Fin.castSucc) (recolourHom_mem_degreePart _)
        (wheelPowers f)) := by
  let _ : CommMonoid (GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (s + 1)))) :=
    { (inferInstance : Monoid (GradedCompletion
        (TangleSpace.degreePart ℂ (colourKinds (s + 1))))) with
      mul_comm := fun x y => Aarhus.commute_coloured x y }
  have hmap : GradedCompletion.map (recolourHom Fin.castSucc) (recolourHom_mem_degreePart _)
      (wheelPowers f) = ∏ i : Fin s, wheelsColour ℂ i.castSucc ^ 2 * invWheelsColour ℂ i.castSucc ^ f i := by
    rw [wheelPowers, map_list_prod, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply, map_mul, map_pow, map_pow, inverse_wheelsColour,
      map_recolourHom_wheelsColour, map_recolourHom_invWheelsColour]
  have hprod : wheelPowers f' =
      ∏ u : Fin (s + 1), wheelsColour ℂ u ^ 2 * invWheelsColour ℂ u ^ f' u := by
    rw [wheelPowers, List.prod_ofFn]
    simp only [inverse_wheelsColour]
  have hv : (∏ i : Fin s, wheelsColour ℂ i.castSucc ^ 2 * invWheelsColour ℂ i.castSucc ^ f' i.castSucc) =
      invWheelsColour ℂ v.castSucc *
        ∏ i : Fin s, wheelsColour ℂ i.castSucc ^ 2 * invWheelsColour ℂ i.castSucc ^ f i := by
    have h : ∀ i : Fin s, wheelsColour ℂ i.castSucc ^ 2 * invWheelsColour ℂ i.castSucc ^ f' i.castSucc =
        (if i = v then invWheelsColour ℂ i.castSucc else 1) *
          (wheelsColour ℂ i.castSucc ^ 2 * invWheelsColour ℂ i.castSucc ^ f i) := fun i => by
      rw [hf]
      split_ifs with h
      · rw [pow_succ' (invWheelsColour ℂ i.castSucc) (f i), mul_left_comm]
      · rw [add_zero, one_mul]
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      if_pos (Finset.mem_univ v)]
  rw [hprod, hmap, Fin.prod_univ_castSucc, hv, hlast, pow_one, sq, mul_assoc (wheelsColour ℂ (Fin.last s)),
    wheelsColour_mul_invWheelsColour, mul_one, mul_comm]

end Published2.PlumbingLMO

end
