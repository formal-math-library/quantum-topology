import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FibreDivision
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulPair
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.OblomkovRozansky.KnorrerReduction

/-!
# The Knörrer reduction for two strands

For `GL₂` the reduction of `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` is `[-y₂, x̃₂]`: on the slice the first factor
is the multiplication with the coordinate `y₁` of the fibre, whose cokernel is the value at
`y₁ = 0`.

## Main results

* `FurtherTheory.KnorrerPair.nonempty_iso`: the isomorphism.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky
open OblomkovRozansky.PairFactorization (pairRep pairRep_apply pairSign pairMap pairMap_apply
  pairObj upperEntry lowerEntry upperEntry_mem lowerEntry_mem strandCharacter strandCharacter_mem
  strandCharacter_rootSubgroup upperEntry_smul lowerEntry_smul potential_two)
open scoped TensorProduct

namespace FurtherTheory.KnorrerPair

/-- The character of the twist for `GL₂`. -/
theorem topCharacter_two (h : EquivGroup Unit 2 2) : topCharacter 2 h =
    ((h.2.1 0 : GL (Fin 2) ℂ).val 0 0)⁻¹ * (h.2.1 0 : GL (Fin 2) ℂ).val 1 1 *
      ((h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ))⁻¹ := by
  have hb := eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (h.2.1 0) 0)
  rw [topCharacter_apply, det_strictConj, finrank_strictUpper_two, univ_root_two,
    Finset.prod_singleton, hb]
  simp

/-- The action on the part that is contracted. -/
theorem fstPart_rep (h : EquivGroup Unit 2 2) (w : tensorPair.carrier) :
    fstPart (twistedRep tensorPair h w) =
      topCharacter 2 h • pairRep ((strandCharacter 1).comp (sliceHom 2)) h (fstPart w) := by
  have e : fstPart.comp (topCharacter 2 h • TensorProduct.map
      (pairRep (strandCharacter 0)⁻¹ (sliceHom 2 h)) (pairRep (strandCharacter 1) (sliceHom 2 h))) =
      (topCharacter 2 h • pairRep ((strandCharacter 1).comp (sliceHom 2)) h).comp fstPart :=
    TensorProduct.ext' fun p q => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, TensorProduct.map_tmul,
        fstPart_tmul, pairRep_apply]
      exact smul_comm _ _ _
  exact LinearMap.congr_fun e w

/-- The action on the reduction, on the part that survives. -/
theorem sndPart_rep (h : EquivGroup Unit 2 2) (w : tensorPair.carrier) :
    sndPart (twistedRep tensorPair h w) = reducedPair.rep h (sndPart w) := by
  have hb : (h.2.1 0 : GL (Fin 2) ℂ).val 0 0 ≠ 0 :=
    left_ne_zero_of_mul_eq_one (borel_diag_mul_inv (h.2.1 0) 0)
  have hb' : (h.2.1 0 : GL (Fin 2) ℂ).val 1 1 ≠ 0 :=
    left_ne_zero_of_mul_eq_one (borel_diag_mul_inv (h.2.1 0) 1)
  have key : topCharacter 2 h * (((strandCharacter 0)⁻¹ (sliceHom 2 h) : ℂˣ) : ℂ) = 1 := by
    rw [topCharacter_two]
    simp [strandCharacter, sliceHom]
    field_simp
  have e : sndPart.comp (topCharacter 2 h • TensorProduct.map
      (pairRep (strandCharacter 0)⁻¹ (sliceHom 2 h)) (pairRep (strandCharacter 1) (sliceHom 2 h))) =
      (pairRep ((strandCharacter 1).comp (sliceHom 2)) h).comp sndPart :=
    TensorProduct.ext' fun p q => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, TensorProduct.map_tmul,
        sndPart_tmul, pairRep_apply, smul_smul, ← mul_assoc, key, one_mul]
      rfl
  exact LinearMap.congr_fun e w

/-- The parity on both parts. -/
theorem parts_sign (w : tensorPair.carrier) :
    fstPart (twistedSign tensorPair w) = -pairSign (fstPart w) ∧
      sndPart (twistedSign tensorPair w) = pairSign (sndPart w) := by
  have hL : (-1 : ℂ) ^ Module.finrank ℂ (strictUpper 2) = -1 := by
    rw [finrank_strictUpper_two, pow_one]
  have e : fstPart.comp ((-1 : ℂ) ^ Module.finrank ℂ (strictUpper 2) •
      TensorProduct.map pairSign pairSign) = -pairSign.comp fstPart :=
    TensorProduct.ext' fun p q => by
      simp [hL, fstPart_tmul, pairSign]
  have e' : sndPart.comp ((-1 : ℂ) ^ Module.finrank ℂ (strictUpper 2) •
      TensorProduct.map pairSign pairSign) = pairSign.comp sndPart :=
    TensorProduct.ext' fun p q => by
      simp [hL, sndPart_tmul, pairSign]
  exact ⟨LinearMap.congr_fun e w, LinearMap.congr_fun e' w⟩

/-- The reduction of the factorization has no corrections. -/
theorem reduction_diff_ne (T : Finset (Root 2 2)) (hT : T ≠ ∅) :
    ((knorrerReduction 2).obj tensorPair).diff T = 0 := by
  funext r
  refine LinearMap.ext fun u => Subtype.ext (funext fun A => ?_)
  show tensorPair.diff T (slicePoint r A) (u.1 A) = 0
  rw [tensorPair_diff_ne hT]
  rfl

/-- The value at `Y₁ = 0`, on the part that survives. -/
def retractionMap : fibreMaps 2 tensorPair.carrier →ₗ[ℂ] ℂ × ℂ where
  toFun u := pairSign (sndPart (u.1 (0 : strictUpper 2)))
  map_add' _ _ := (congrArg pairSign (map_add sndPart _ _)).trans (map_add _ _ _)
  map_smul' _ _ := (congrArg pairSign (map_smul sndPart _ _)).trans (map_smul _ _ _)

/-- The constants with values in the part that survives. -/
def inclusionMap : ℂ × ℂ →ₗ[ℂ] fibreMaps 2 tensorPair.carrier :=
  ((LinearMap.pi fun _ => (TensorProduct.mk ℂ (ℂ × ℂ) (ℂ × ℂ) (0, 1)).comp pairSign).codRestrict
    (fibreMaps 2 ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))) fun _ => const_mem_regularMaps _ :
      ℂ × ℂ →ₗ[ℂ] fibreMaps 2 ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)))

/-- The parts of the values of the inclusion. -/
theorem parts_inclusionMap (q : ℂ × ℂ) (A : strictUpper 2) :
    fstPart ((inclusionMap q).1 A) = 0 ∧ sndPart ((inclusionMap q).1 A) = pairSign q :=
  ⟨zero_smul ℂ (pairSign q), one_smul ℂ (pairSign q)⟩

/-- The inclusion is a section of the retraction. -/
theorem retractionMap_inclusionMap (q : ℂ × ℂ) : retractionMap (inclusionMap q) = q := by
  have e : retractionMap (inclusionMap q) =
    pairSign (sndPart (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] pairSign q)) := rfl
  rw [e, sndPart_tmul, one_smul, pairSign_pairSign]

/-- The retraction as a map of factorizations. -/
def retraction : (knorrerReduction 2).obj tensorPair ⟶ reducedPair :=
  EquivariantFactorization.strictHom reduction_diff_ne reducedPair_diff_ne (fun _ => retractionMap)
    (fun w => const_mem_regularMaps _)
    (fun _ u => (congrArg pairSign (parts_sign (u.1 (0 : strictUpper 2))).2).symm)
    (fun g _ u => by
      have h0 : (((knorrerReduction 2).obj tensorPair).rep g u).1 (0 : strictUpper 2) =
          twistedRep tensorPair g (u.1 (0 : strictUpper 2)) :=
        congrArg (fun A => twistedRep tensorPair g (u.1 A)) (smul_zero_fibre g⁻¹)
      exact (congrArg (fun w => pairSign (sndPart w)) h0).trans
        ((congrArg pairSign (sndPart_rep g _)).trans (reducedPair.sign_rep g _)))
    fun r u => by
      have e := (diff_slicePoint r 0 (u.1 (0 : strictUpper 2))).2
      have e' : pairSign ((0 : strictUpper 2).1 0 1 • fstPart (u.1 (0 : strictUpper 2)) -
          pairMap (-r.Y 0 1) (conjEntry r) (sndPart (u.1 (0 : strictUpper 2)))) =
          pairMap (-r.Y 0 1) (conjEntry r) (pairSign (sndPart (u.1 (0 : strictUpper 2)))) := by
        rw [map_sub, pairSign_pairMap]
        simp
      exact (congrArg pairSign e).trans (e'.trans (reducedPair_diff r _).symm)

/-- The group preserves the image of the inclusion. -/
theorem fstPart_inclusionMap_rep (g : EquivGroup Unit 2 2) (q : ℂ × ℂ) (A : strictUpper 2) :
    fstPart (twistedRep tensorPair g ((inclusionMap q).1 A)) = 0 := by
  refine (fstPart_rep g _).trans ?_
  have e : fstPart ((inclusionMap q).1 A) = 0 := (parts_inclusionMap q A).1
  exact (congrArg (fun v => topCharacter 2 g • pairRep _ g v) e).trans (by rw [map_zero, smul_zero])

/-- The differential on the image of the inclusion. -/
theorem diff_inclusionMap (r : (reducedSpace 2).Point) (q : ℂ × ℂ) (A : strictUpper 2) :
    fstPart (tensorPair.diff ∅ (slicePoint r A) ((inclusionMap q).1 A)) = 0 ∧
      sndPart (tensorPair.diff ∅ (slicePoint r A) ((inclusionMap q).1 A)) =
        pairSign (pairMap (-r.Y 0 1) (conjEntry r) q) := by
  obtain ⟨e, e'⟩ := diff_slicePoint r A ((inclusionMap q).1 A)
  obtain ⟨h, h'⟩ := parts_inclusionMap q A
  exact ⟨e.trans ((congrArg _ h).trans (map_zero _)), e'.trans ((congrArg₂ (fun u v =>
    A.1 0 1 • u - pairMap (-r.Y 0 1) (conjEntry r) v) h h').trans (by
      rw [smul_zero, zero_sub, pairSign_pairMap]))⟩

/-- The inclusion as a map of factorizations. -/
def inclusion : reducedPair ⟶ (knorrerReduction 2).obj tensorPair :=
  EquivariantFactorization.strictHom reducedPair_diff_ne reduction_diff_ne (fun _ => inclusionMap)
    (fun w => const_mem_regularMaps _)
    (fun _ q => Subtype.ext (funext fun A => by
      have e := parts_sign ((inclusionMap q).1 A)
      rw [(parts_inclusionMap q A).1, (parts_inclusionMap q A).2, map_zero, neg_zero] at e
      exact ext_parts (e.1.trans (parts_inclusionMap (pairSign q) A).1.symm)
        (e.2.trans (parts_inclusionMap (pairSign q) A).2.symm)))
    (fun g _ q => Subtype.ext (funext fun A => ext_parts
      ((parts_inclusionMap _ A).1.trans (fstPart_inclusionMap_rep g q A).symm)
      ((parts_inclusionMap _ A).2.trans ((reducedPair.sign_rep g q).trans
        ((sndPart_rep g _).trans (congrArg _ (parts_inclusionMap q A).2)).symm))))
    fun r q => Subtype.ext (funext fun A => ext_parts
      ((parts_inclusionMap _ A).1.trans (diff_inclusionMap r q A).1.symm)
      ((parts_inclusionMap _ A).2.trans ((congrArg pairSign (reducedPair_diff r q)).trans
        (diff_inclusionMap r q A).2.symm)))

/-- The division by `y₁`, from the second coordinate of the first factor to the first. -/
def homotopyMap : fibreMaps 2 tensorPair.carrier →ₗ[ℂ] fibreMaps 2 tensorPair.carrier :=
  (fibreMap (TensorProduct.mk ℂ (ℂ × ℂ) (ℂ × ℂ) (1, 0)) :
    fibreMaps 2 (ℂ × ℂ) →ₗ[ℂ] fibreMaps 2 ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))).comp
      (divide.comp (fibreMap sndPart))

/-- The quotient by `y₁` of the part that survives. -/
def quotientPart (u : fibreMaps 2 tensorPair.carrier) : fibreMaps 2 (ℂ × ℂ) :=
  divide (fibreMap sndPart u)

/-- The parts of the values of the homotopy. -/
theorem parts_homotopyMap (u : fibreMaps 2 tensorPair.carrier) (A : strictUpper 2) :
    fstPart ((homotopyMap u).1 A) = (quotientPart u).1 A ∧ sndPart ((homotopyMap u).1 A) = 0 :=
  ⟨one_smul ℂ ((quotientPart u).1 A), zero_smul ℂ ((quotientPart u).1 A)⟩

/-- The quotient, multiplied with the coordinate. -/
theorem coordinate_smul_quotientPart (u : fibreMaps 2 tensorPair.carrier) (A : strictUpper 2) :
    A.1 0 1 • (quotientPart u).1 A = sndPart (u.1 A) - sndPart (u.1 (0 : strictUpper 2)) :=
  coordinate_smul_divide _ A

/-- The quotient is determined by its product with the coordinate. -/
theorem quotientPart_eq {u : fibreMaps 2 tensorPair.carrier} {g : fibreMaps 2 (ℂ × ℂ)}
    (h : ∀ A : strictUpper 2, A.1 0 1 • g.1 A =
      sndPart (u.1 A) - sndPart (u.1 (0 : strictUpper 2))) : quotientPart u = g :=
  divide_eq h

/-- The quotient and the parity. -/
theorem quotientPart_sign (u : fibreMaps 2 tensorPair.carrier) :
    quotientPart (((knorrerReduction 2).obj tensorPair).sign u) =
      fibreMap pairSign (quotientPart u) :=
  quotientPart_eq fun A => by
    have e : ∀ A : strictUpper 2, sndPart ((((knorrerReduction 2).obj tensorPair).sign u).1 A) =
      pairSign (sndPart (u.1 A)) := fun A => (parts_sign (u.1 A)).2
    rw [e, e, ← map_sub, ← coordinate_smul_quotientPart, map_smul]
    rfl

/-- The action on the coordinate of the fibre. -/
theorem coordinate_smul (g : EquivGroup Unit 2 2) (A : strictUpper 2) :
    (g.2.2.2 : ℂ)⁻¹ * topCharacter 2 g * A.1 0 1 = (g⁻¹ • A : strictUpper 2).1 0 1 := by
  obtain ⟨B, rfl⟩ : ∃ B : strictUpper 2, A = g • B := ⟨g⁻¹ • A, (smul_inv_smul g A).symm⟩
  have hb : (g.2.1 0 : GL (Fin 2) ℂ).val 0 0 ≠ 0 :=
    left_ne_zero_of_mul_eq_one (borel_diag_mul_inv (g.2.1 0) 0)
  have hb' := eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (g.2.1 0) 1)
  have hb1 : (g.2.1 0 : GL (Fin 2) ℂ).val 1 1 ≠ 0 :=
    left_ne_zero_of_mul_eq_one (borel_diag_mul_inv (g.2.1 0) 1)
  have h10 : ((g.2.1 0 : GL (Fin 2) ℂ)⁻¹).val 0 0 * 0 = 0 := mul_zero _
  rw [inv_smul_smul, topCharacter_two, coe_smul_strictUpper, Matrix.smul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, B.2 0 0 le_rfl, B.2 1 0 (by decide),
    B.2 1 1 le_rfl]
  rw [← Subgroup.coe_inv, hb']
  simp
  field_simp

/-- The quotient and the action of the group. -/
theorem quotientPart_rep (g : EquivGroup Unit 2 2) (u : fibreMaps 2 tensorPair.carrier) :
    quotientPart (((knorrerReduction 2).obj tensorPair).rep g u) =
      ((g.2.2.2 : ℂ)⁻¹ * topCharacter 2 g) • regularMapsRep (sliceFibre 2)
        (pairRep ((strandCharacter 1).comp (sliceHom 2))) g (quotientPart u) :=
  quotientPart_eq fun A => by
    have e : ∀ A : strictUpper 2,
        sndPart ((((knorrerReduction 2).obj tensorPair).rep g u).1 A) =
          pairRep ((strandCharacter 1).comp (sliceHom 2)) g
            (sndPart (u.1 (g⁻¹ • A : strictUpper 2))) := fun A =>
      sndPart_rep g (u.1 (g⁻¹ • A : strictUpper 2))
    have e' : (((g.2.2.2 : ℂ)⁻¹ * topCharacter 2 g) • regularMapsRep (sliceFibre 2)
        (pairRep ((strandCharacter 1).comp (sliceHom 2))) g (quotientPart u)).1 A =
      ((g.2.2.2 : ℂ)⁻¹ * topCharacter 2 g) • pairRep ((strandCharacter 1).comp (sliceHom 2)) g
        ((quotientPart u).1 (g⁻¹ • A : strictUpper 2)) := rfl
    rw [e, e, e', smul_zero_fibre, smul_smul, mul_comm (A.1 0 1), coordinate_smul, ← map_smul,
      coordinate_smul_quotientPart, map_sub]

/-- The differential of the reduction. -/
def reducedDiff (r : (reducedSpace 2).Point) :
    fibreMaps 2 tensorPair.carrier →ₗ[ℂ] fibreMaps 2 tensorPair.carrier :=
  ((knorrerReduction 2).obj tensorPair).diff ∅ r

/-- The quotient and the differential. -/
theorem quotientPart_diff (r : (reducedSpace 2).Point) (u : fibreMaps 2 tensorPair.carrier) :
    quotientPart (reducedDiff r u) =
      fibreMap fstPart u - fibreMap (pairMap (-r.Y 0 1) (conjEntry r)) (quotientPart u) :=
  quotientPart_eq fun A => by
    have e : ∀ A : strictUpper 2,
        sndPart ((reducedDiff r u).1 A) =
          A.1 0 1 • fstPart (u.1 A) - pairMap (-r.Y 0 1) (conjEntry r) (sndPart (u.1 A)) :=
      fun A => (diff_slicePoint r A (u.1 A)).2
    have e' : (fibreMap fstPart u - fibreMap (pairMap (-r.Y 0 1) (conjEntry r)) (quotientPart u) :
        fibreMaps 2 (ℂ × ℂ)).1 A =
      fstPart (u.1 A) - pairMap (-r.Y 0 1) (conjEntry r) ((quotientPart u).1 A) := rfl
    rw [e, e, e', smul_sub, ← map_smul, coordinate_smul_quotientPart, map_sub]
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, zero_smul]
    abel

/-- The homotopy is odd. -/
theorem homotopyMap_sign (u : fibreMaps 2 tensorPair.carrier) :
    ((knorrerReduction 2).obj tensorPair).sign (homotopyMap u) =
      -homotopyMap (((knorrerReduction 2).obj tensorPair).sign u) :=
  Subtype.ext (funext fun A => by
    obtain ⟨h, h'⟩ := parts_homotopyMap u A
    obtain ⟨e, e'⟩ := parts_sign ((homotopyMap u).1 A)
    obtain ⟨k, k'⟩ := parts_homotopyMap (((knorrerReduction 2).obj tensorPair).sign u) A
    rw [quotientPart_sign] at k
    refine ext_parts (e.trans ?_) (e'.trans ?_)
    · exact (congrArg (fun v => -pairSign v) h).trans
        ((congrArg Neg.neg k).symm.trans (map_neg fstPart _).symm)
    · exact (congrArg pairSign h').trans ((map_zero _).trans
        ((neg_zero.symm.trans (congrArg Neg.neg k').symm).trans (map_neg sndPart _).symm)))

/-- The homotopy has the weight of `t⁻¹`. -/
theorem homotopyMap_rep (g : EquivGroup Unit 2 2) (u : fibreMaps 2 tensorPair.carrier) :
    homotopyMap (((knorrerReduction 2).obj tensorPair).rep g u) =
      (g.2.2.2 : ℂ)⁻¹ • ((knorrerReduction 2).obj tensorPair).rep g (homotopyMap u) :=
  Subtype.ext (funext fun A => by
    obtain ⟨h, h'⟩ := parts_homotopyMap u (g⁻¹ • A : strictUpper 2)
    obtain ⟨k, k'⟩ := parts_homotopyMap (((knorrerReduction 2).obj tensorPair).rep g u) A
    have e := fstPart_rep g ((homotopyMap u).1 (g⁻¹ • A : strictUpper 2))
    have e' := sndPart_rep g ((homotopyMap u).1 (g⁻¹ • A : strictUpper 2))
    rw [quotientPart_rep] at k
    refine ext_parts (k.trans ?_) (k'.trans ?_)
    · refine Eq.trans ?_ (map_smul fstPart _ _).symm
      refine Eq.trans ?_ (congrArg (fun v => (g.2.2.2 : ℂ)⁻¹ • v) e.symm)
      refine Eq.trans ?_ (congrArg (fun v => (g.2.2.2 : ℂ)⁻¹ • topCharacter 2 g •
        pairRep ((strandCharacter 1).comp (sliceHom 2)) g v) h.symm)
      exact mul_smul (g.2.2.2 : ℂ)⁻¹ (topCharacter 2 g) (pairRep
        ((strandCharacter 1).comp (sliceHom 2)) g ((quotientPart u).1 (g⁻¹ • A : strictUpper 2)))
    · refine Eq.trans ?_ (map_smul sndPart _ _).symm
      refine Eq.trans ?_ (congrArg (fun v => (g.2.2.2 : ℂ)⁻¹ • v) e'.symm)
      refine Eq.trans ?_ (congrArg (fun v => (g.2.2.2 : ℂ)⁻¹ • reducedPair.rep g v) h'.symm)
      exact ((congrArg _ (map_zero _)).trans (smul_zero _)).symm)

/-- The homotopy contracts the complement of the image of the inclusion. -/
theorem sub_inclusion_retraction (r : (reducedSpace 2).Point)
    (u : fibreMaps 2 tensorPair.carrier) :
    u - inclusionMap (retractionMap u) =
      reducedDiff r (homotopyMap u) + homotopyMap (reducedDiff r u) :=
  Subtype.ext (funext fun A => by
    obtain ⟨h, h'⟩ := parts_homotopyMap u A
    obtain ⟨k, k'⟩ := parts_homotopyMap (reducedDiff r u) A
    obtain ⟨e, e'⟩ := diff_slicePoint r A ((homotopyMap u).1 A)
    obtain ⟨i, i'⟩ := parts_inclusionMap (retractionMap u) A
    rw [quotientPart_diff] at k
    have hk : (fibreMap fstPart u - fibreMap (pairMap (-r.Y 0 1) (conjEntry r)) (quotientPart u) :
        fibreMaps 2 (ℂ × ℂ)).1 A =
      fstPart (u.1 A) - pairMap (-r.Y 0 1) (conjEntry r) ((quotientPart u).1 A) := rfl
    have hr : pairSign (retractionMap u) = sndPart (u.1 (0 : strictUpper 2)) := pairSign_pairSign _
    have hq := coordinate_smul_quotientPart u A
    refine ext_parts ?_ ?_
    · refine (map_sub fstPart _ _).trans (Eq.trans ?_ (map_add fstPart _ _).symm)
      refine (congrArg (fun v => fstPart (u.1 A) - v) i).trans
        (Eq.trans ?_ (congrArg₂ (· + ·) (e.trans (congrArg _ h)) (k.trans hk)).symm)
      abel
    · refine (map_sub sndPart _ _).trans (Eq.trans ?_ (map_add sndPart _ _).symm)
      refine (congrArg (fun v => sndPart (u.1 A) - v) (i'.trans hr)).trans
        (Eq.trans ?_ (congrArg₂ (· + ·) (e'.trans (congrArg₂ (fun v w =>
          A.1 0 1 • v - pairMap (-r.Y 0 1) (conjEntry r) w) h h')) k').symm)
      rw [hq, map_zero, sub_zero, add_zero])

/-- The reduction of `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` is `[-y₂, x̃₂]`. -/
theorem nonempty_iso : Nonempty
    ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        ((knorrerReduction 2).obj tensorPair) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        reducedPair) :=
  EquivariantFactorization.nonempty_iso_of_strictRetract reduction_diff_ne retraction inclusion
    rfl rfl (fun _ => retractionMap_inclusionMap) (fun _ => homotopyMap)
    (fun _ => const_mem_regularMaps _)
    (fun _ => homotopyMap_sign) (fun g _ => homotopyMap_rep g) sub_inclusion_retraction

end FurtherTheory.KnorrerPair
