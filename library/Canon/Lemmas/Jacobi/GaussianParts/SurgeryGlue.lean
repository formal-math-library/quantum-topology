import Canon.Lemmas.Jacobi.GaussianParts.SplitRecolour
import Canon.Lemmas.Jacobi.GaussianParts.StrutFree
import Canon.Lemmas.Jacobi.GaussianParts.TwoColours
import Canon.Lemmas.Jacobi.Wheeling.WheeledColours
import Canon.Lemmas.Jacobi.Wheeling.WheelingProduct

/-!
# Dividing out the wheeling from a pairing

An open diagram glued through a strut with weight `c` to itself and through a unit strut to a
scaled wheels element splits into the part that wheeling closes up and the wheeled diagram glued
with the same weights to the scaled wheels element over the wheels element.

## Main definitions and results

* `Jacobi.GaussianParts.surgeryWeights c`: the weights.
* `Jacobi.GaussianParts.surgeryGlue c t`: the gluing of the wheeled diagram.
* `Jacobi.GaussianParts.surgeryGlue_split`: the splitting.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

/-- The wheeling map at a colour of an open diagram at that colour. -/
theorem wheelingOver_singleton_atColour (c : Colour q) (y : OpenSpace k) :
    wheelingOver k (colourKinds q) [c] (fun _ _ => Or.inl rfl) (atColour k c y) =
      atColour k c (wheelingMap k () (Or.inl rfl) y) := by
  have hlist : [c].filterMap (fun s => if s = c then some () else none) = [()] := by simp
  rw [atColour_eq_embedSites, atColour_eq_embedSites,
    wheelingOver_embedSites k _ (colourKinds q) (isPartialInv_const_unit c)
      (fun _ => colourKinds_eq q c) [c] _ fun _ _ => Or.inl rfl,
    wheelingOver_congr (κT := fun _ : Unit => SiteKind.asterisk) k hlist _
      fun _ _ => Or.inl rfl]
  rfl

/-- The wheeling map at a colour moves past a factor without legs of that colour. -/
theorem wheelingOver_singleton_mul {c : Colour q} {S : Set (Colour q)} (hc : c ∉ S) {d : ℕ}
    {f : TangleSpace k (colourKinds q)} (hf : f ∈ strutlessPart k S d)
    (g : TangleSpace k (colourKinds q)) :
    wheelingOver k (colourKinds q) [c] (fun _ _ => Or.inl rfl) (f * g) =
      f * wheelingOver k (colourKinds q) [c] (fun _ _ => Or.inl rfl) g := by
  have hf' : f ∈ legsOnly k (colourKinds q) S := by
    refine Submodule.span_le.mpr ?_ hf
    rintro _ ⟨D, -, -, hD, rfl⟩
    refine of_mem_legsOnly fun c' hc' => List.length_eq_zero_iff.mpr
      (List.eq_nil_iff_forall_not_mem.mpr fun l hl => hc' ?_)
    rw [← D.site_eq_of_mem hl]
    exact hD l
  have : Fact (∀ s : Colour q, colourKinds q s = SiteKind.interval ∨
      colourKinds q s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  rw [wheelingOver_cons, wheelingOver_nil, LinearMap.comp_id,
    wheelingMap_mul_of_legFree_eq_left c _ (legFree_eq_self_of_mem_legsOnly hf' hc _)]

/-- The weights of an open diagram at the colour `0` and a series at the colour `1`. -/
def surgeryWeights (c : k) : Matrix (Colour 2) (Colour 2) k := !![c, -1; -1, 0]

omit [CharZero k] in
/-- The weights are symmetric. -/
theorem isSymm_surgeryWeights (c : k) : (surgeryWeights c).IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- The scaled wheels element over the wheels element, at the colour `1`. -/
def surgeryWheels (t : k) : GradedCompletion (degreePart k (colourKinds 2)) :=
  invWheelsColour k 1 * scaledWheelsColour t 1

/-- The quotient of wheels elements is balanced. -/
theorem surgeryWheels_mem_balancedSeries (t : k) : surgeryWheels t ∈ balancedSeries k 2 :=
  (balancedSeries k 2).mul_mem (invWheelsColour_mem_balancedSeries _)
    (scaledWheelsColour_mem_balancedSeries _ _)

/-- The quotient of wheels elements is strutless, at its colour. -/
theorem component_surgeryWheels_mem (t : k) (d : ℕ) :
    component _ d (surgeryWheels t) ∈ strutlessPart k {(1 : Colour 2)} d := by
  have h := component_invWheelsColour_mul_mem (c := (1 : Colour 2))
    (component_scaledWheelsColour_mem t 1) d
  rwa [Set.insert_eq_of_mem (Set.mem_singleton _)] at h

variable (c t : k)

/-- An open diagram, wheeled, glued with the quotient of wheels elements. -/
def surgeryGlue : TangleSpace k (colourKinds 1) →ₗ[k] Space.Completed k :=
  (glueSeries ((strutPairing (surgeryWeights c)).comp
      (firstStageMap (0 : Matrix (Colour 2) (Colour 2) k)))
    (barPlainSeries (wheelsColour k 0) (surgeryWheels t))).comp
    (recolourHom fun _ => Fin.natAdd 2 0).toLinearMap

/-- The part that wheeling closes up. -/
def vacuumGlue : TangleSpace k (colourKinds 1) →ₗ[k] Space.Completed k :=
  (glueSeries (strutPairing (firstMatrix (0 : Matrix (Colour 2) (Colour 2) k)))
    (barPlainSeries (wheelsColour k 0) (surgeryWheels t))).comp
    (recolourHom fun _ => Fin.natAdd 2 0).toLinearMap

/-- **The value of the gluing on an open diagram.** -/
theorem surgeryGlue_atColour {j : ℕ} {y : OpenSpace k} (hy : y ∈ OpenSpace.wheelsSpan k j) :
    surgeryGlue c t (atColour k 0 y) =
      glueSeries (strutPairing (surgeryWeights c)) (surgeryWheels t)
        (atColour k 0 (wheelingMap k () (Or.inl rfl) y)) := by
  rw [surgeryGlue, LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolourHom_atColour]
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨C, hC, hV, rfl⟩ := hy
    set x := atColour k (0 : Colour 2) (of k _ C)
    have hx : x ∈ strutlessPart k {(0 : Colour 2)} j :=
      atColour_mem_strutlessPart 0 (Submodule.subset_span ⟨C, hC, hV, rfl⟩)
    have hdeg : x ∈ degreePart k (colourKinds 2) C.degree :=
      atColour_mem_degreePart 0 _ _ (of_mem_degreePart k _ C)
    have hF : surgeryWheels t ∈ balancedSeries k 2 := surgeryWheels_mem_balancedSeries t
    rw [← recolourHom_atColour (Fin.natAdd 2) (0 : Colour 2) (of k _ C)]
    refine GradedCompletion.ext fun a => ?_
    rw [component_glueSeries, component_glueSeries]
    set Z : ℕ → TangleSpace k (colourKinds 2) := fun m => component _ m (surgeryWheels t) * x
    have hZ : ∀ m, Z m ∈ strutlessPart k Set.univ (m + j) := fun m =>
      mul_mem_strutlessPart (balancedPart_le_strutlessPart m (hF m))
        (strutlessPart_mono (Set.subset_univ _) _ hx)
    have hZd : ∀ m, Z m ∈ degreePart k (colourKinds 2) (m + C.degree) := fun m =>
      SetLike.mul_mem_graded (balancedPart_le_degreePart m (hF m)) hdeg
    set Y : ℕ × ℕ → Space k Empty := fun z => Space.vertexProj k Empty (2 * a)
      (strutPairing (surgeryWeights c)
        (colouredDiffOp k (component _ z.1 (wheelsColour k (0 : Colour 2))) (Z z.2)))
    have hop : ∀ i m, firstStageMap (0 : Matrix (Colour 2) (Colour 2) k)
        (barPlain (component _ i (wheelsColour k (0 : Colour 2))) (Z m)) =
        colouredDiffOp k (component _ i (wheelsColour k (0 : Colour 2))) (Z m) := fun i m =>
      (colouredDiffOp_eq_firstStageMap (wheelsColour_mem_balancedSeries 0 i)
        (strutlessPart_le_strutFreePart _ _ (hZ m))).symm
    have hY : ∀ i m, 2 * a < i + m → Y (i, m) = 0 := fun i m h => by
      simp only [Y]
      rw [← hop]
      refine Space.vertexProj_of_mem_ne k (e := i + (m + j)) (by omega)
        (strutPairing_mem_trivalentPart _ (firstStageMap_mem_strutlessPart _
          (mul_mem_strutlessPart (recolourHom_mem_strutlessPart _
            (balancedPart_le_strutlessPart i (wheelsColour_mem_balancedSeries 0 i)))
            (recolourHom_mem_strutlessPart _ (hZ m)))))
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_)
      ((GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (2 * a) Y
        fun z hz => hY _ _ hz).trans ?_)
    · simp only [component_mul, component_map, Finset.sum_mul, map_sum, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Y, ← hop, Z, barPlain, map_mul, mul_assoc]
      rfl
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← wheelingOver_singleton_atColour,
      ← wheelingOver_singleton_mul (S := {(1 : Colour 2)}) (by decide)
        (component_surgeryWheels_mem t m), wheelingOver_eq_sum [(0 : Colour 2)] _ (hZd m),
      List.map_singleton, List.prod_singleton, map_sum, map_sum]
    obtain ⟨N, hN₁, hN₂⟩ : ∃ N, 2 * a + 1 ≤ N ∧ 2 * (m + C.degree) + 1 ≤ N :=
      ⟨_, le_max_left _ _, le_max_right _ _⟩
    rw [Finset.sum_subset (Finset.range_mono hN₁) fun i _ hi => hY i m
      (by simp only [Finset.mem_range] at hi; omega)]
    refine (Finset.sum_subset (Finset.range_mono hN₂) fun i _ hi => ?_).symm
    simp only [Y]
    rw [colouredDiffOp_eq_zero (wheelsColour_mem_balancedSeries 0 i) (hZd m)
      (by simp only [Finset.mem_range] at hi; omega), map_zero, map_zero]
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul r u _ hu => simp only [map_smul, hu]

/-- The colours `x`, barred `x` and `y` of the four. -/
def surgeryColours : Colour 3 → Colour (2 + 2) :=
  ![Fin.natAdd 2 0, Fin.castAdd 2 0, Fin.natAdd 2 1]

/-- The series of the two stages comes from three colours. -/
theorem barPlainSeries_surgeryWheels :
    barPlainSeries (wheelsColour k 0) (surgeryWheels t) =
      GradedCompletion.map (recolourHom surgeryColours) (recolourHom_mem_degreePart _)
        (wheelsColour k 1 * (invWheelsColour k 2 * scaledWheelsColour t 2)) := by
  rw [barPlainSeries, surgeryWheels, map_mul, map_mul, map_mul, map_recolourHom_wheelsColour,
    map_recolourHom_wheelsColour, map_recolourHom_invWheelsColour,
    map_recolourHom_invWheelsColour, map_recolourHom_scaledWheelsColour,
    map_recolourHom_scaledWheelsColour]
  rfl

omit [CharZero k] in
/-- An open diagram at the colour `x` of the four comes from three colours. -/
theorem recolourHom_surgeryColours (x : TangleSpace k (colourKinds 1)) :
    recolourHom (fun _ : Colour 1 => Fin.natAdd 2 (0 : Colour 2)) x =
      recolourHom surgeryColours (recolourHom (fun _ : Colour 1 => (0 : Colour 3)) x) := by
  simp only [recolourHom, AlgHom.ofLinearMap_apply, recolour_recolour]
  rfl

omit [CharZero k] in
/-- The first stage without a quadratic on four colours. -/
theorem firstMatrix_zero_two :
    firstMatrix (0 : Matrix (Colour 2) (Colour 2) k) =
      !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0] := by
  ext i j
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      rw [firstMatrix_castAdd_castAdd]
      fin_cases a <;> fin_cases b <;> simp [Fin.castAdd, Fin.castLE]
    | right b =>
      rw [firstMatrix_castAdd_natAdd]
      fin_cases a <;> fin_cases b <;> simp [Fin.castAdd, Fin.castLE, Fin.natAdd]
  | right a =>
    induction j using Fin.addCases with
    | left b =>
      rw [(isSymm_firstMatrix (Matrix.isSymm_zero (n := Colour 2) (α := k))).apply
        (Fin.castAdd 2 b), firstMatrix_castAdd_natAdd]
      fin_cases a <;> fin_cases b <;> simp [Fin.castAdd, Fin.castLE, Fin.natAdd]
    | right b =>
      rw [firstMatrix_natAdd_natAdd]
      fin_cases a <;> fin_cases b <;> simp [Fin.natAdd]

omit [CharZero k] in
/-- The substitution without a quadratic on four colours. -/
theorem substMatrix_zero_two :
    substMatrix (0 : Matrix (Colour 2) (Colour 2) k) = !![0, 0; 0, 0; 1, 0; 0, 1] := by
  ext i b
  induction i using Fin.addCases with
  | left a =>
    rw [substMatrix_castAdd]
    fin_cases a <;> fin_cases b <;> simp [Fin.castAdd, Fin.castLE]
  | right a =>
    rw [substMatrix_natAdd]
    fin_cases a <;> fin_cases b <;> simp [Fin.natAdd]

omit [CharZero k] in
/-- The matrix of both stages, pulled back to three colours. -/
theorem stages_submatrix_surgeryColours :
    (firstMatrix (0 : Matrix (Colour 2) (Colour 2) k) +
        secondMatrix (0 : Matrix (Colour 2) (Colour 2) k) (surgeryWeights c)).submatrix
          surgeryColours surgeryColours =
      (surgeryWeights c).submatrix ![0, 1, 1] ![0, 1, 1] := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, secondMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, firstMatrix_zero_two, substMatrix_zero_two]
  fin_cases i <;> fin_cases j <;> simp [surgeryColours, surgeryWeights, Fin.natAdd]

/-- **The splitting**: what wheeling closes up times the wheeled diagram glued with the quotient
is the diagram glued with the scaled wheels element. -/
theorem surgeryGlue_split {x : TangleSpace k (colourKinds 1)} (hx : x ∈ strutFreePart k 1) :
    splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul k (Space.Completed k)).compl₁₂ (vacuumGlue t) (surgeryGlue c t)) x =
      glueSeries (strutPairing (surgeryWeights c)) (scaledWheelsColour t 1)
        (recolourHom (fun _ => 0) x) := by
  have hb : barPlainSeries (wheelsColour k 0) (surgeryWheels t) ∈ balancedSeries k (2 + 2) :=
    (balancedSeries k _).mul_mem (map_recolourHom_mem_balancedSeries _
      (wheelsColour_mem_balancedSeries _))
      (map_recolourHom_mem_balancedSeries _ (surgeryWheels_mem_balancedSeries t))
  have hg : barPlainSeries (wheelsColour k 0) (surgeryWheels t) ∈ groupLikeSeries k (2 + 2) := by
    rw [barPlainSeries, surgeryWheels, map_mul, map_recolourHom_wheelsColour,
      map_recolourHom_invWheelsColour, map_recolourHom_scaledWheelsColour]
    exact (groupLikeSeries k _).mul_mem (wheelsColour_mem_groupLikeSeries _)
      ((groupLikeSeries k _).mul_mem (invWheelsColour_mem_groupLikeSeries _)
        (scaledWheelsColour_mem_groupLikeSeries _ _))
  have h := glueSeries_stages (Λ := (0 : Matrix (Colour 2) (Colour 2) k)) (A := surgeryWeights c)
    hb hg (recolourHom_mem_strutFreePart (fun _ => Fin.natAdd 2 (0 : Colour 2)) hx)
  rw [splitMap_recolourHom] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg (fun β => splitMap colourKinds_ne_circledAsterisk β x)
      (LinearMap.ext₂ fun _ _ => rfl)
  rw [barPlainSeries_surgeryWheels, recolourHom_surgeryColours, glueSeries_recolourHom,
    stages_submatrix_surgeryColours, ← glueSeries_recolourHom]
  congr 1
  · rw [map_mul, map_mul, map_recolourHom_wheelsColour, map_recolourHom_invWheelsColour,
      map_recolourHom_scaledWheelsColour]
    refine congrArg (glueSeries _) ?_
    change wheelsColour k (1 : Colour 2) * (invWheelsColour k 1 * scaledWheelsColour t 1) = _
    rw [← mul_assoc, wheelsColour_mul_invWheelsColour, one_mul]
  · simp only [recolourHom, AlgHom.ofLinearMap_apply, recolour_recolour]
    rfl

/-- What wheeling closes up, computed on two colours. -/
theorem vacuumGlue_eq (x : TangleSpace k (colourKinds 1)) :
    vacuumGlue t x = glueSeries (strutPairing (surgeryWeights 0)) (wheelsColour k 1)
      (recolourHom (fun _ => 0) x) := by
  rw [vacuumGlue, LinearMap.comp_apply, AlgHom.toLinearMap_apply, barPlainSeries_surgeryWheels,
    recolourHom_surgeryColours, glueSeries_recolourHom]
  set M := (firstMatrix (0 : Matrix (Colour 2) (Colour 2) k)).submatrix surgeryColours
    surgeryColours
  have hM : M.IsSymm := (isSymm_firstMatrix Matrix.isSymm_zero).submatrix _
  have hrow : ∀ i, M 2 i = 0 := fun i => by
    simp only [M, Matrix.submatrix_apply, firstMatrix_zero_two]
    fin_cases i <;> simp [surgeryColours, Fin.natAdd]
  have hcomm : wheelsColour k (1 : Colour 3) * (invWheelsColour k 2 * scaledWheelsColour t 2) =
      invWheelsColour k 2 * scaledWheelsColour t 2 * wheelsColour k 1 := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_mul, component_mul _ (_ * _), ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun i _ => colouredOpenAlgebra.mul_comm k 3 _ _
  have hH : ∀ d, component _ d (invWheelsColour k (2 : Colour 3) * scaledWheelsColour t 2) ∈
      strutlessPart k {(2 : Colour 3)} d := fun d => by
    have h := component_invWheelsColour_mul_mem (c := (2 : Colour 3))
      (component_scaledWheelsColour_mem t 2) d
    rwa [Set.insert_eq_of_mem (Set.mem_singleton _)] at h
  rw [hcomm, glueSeries_mul_of_rows_eq_zero hM (S := {2}) (by rintro _ rfl; exact hrow) hH ?_,
    show recolourHom (fun _ : Colour 1 => (0 : Colour 3)) x =
      recolourHom ![0, 1] (recolourHom (fun _ : Colour 1 => (0 : Colour 2)) x) by
      simp only [recolourHom, AlgHom.ofLinearMap_apply, recolour_recolour]; rfl,
    show wheelsColour k (1 : Colour 3) = GradedCompletion.map (recolourHom ![0, 1])
      (recolourHom_mem_degreePart _) (wheelsColour k (1 : Colour 2)) by
      rw [map_recolourHom_wheelsColour]; rfl,
    glueSeries_recolourHom]
  · congr 3
    ext i j
    simp only [M, Matrix.submatrix_apply, firstMatrix_zero_two]
    fin_cases i <;> fin_cases j <;> simp [surgeryColours, surgeryWeights, Fin.natAdd]
  · rw [component_zero_mul, component_scaledWheelsColour, pow_zero, one_smul,
      component_zero_wheelsColour, mul_one, invWheelsColour, component_exp]
    simp

end GaussianParts

end Jacobi

end
