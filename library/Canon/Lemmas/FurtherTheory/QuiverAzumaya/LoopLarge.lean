/-
Lower bounds for the dimensions of representations of a loop.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CodimOne
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopEdge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopTwist
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.OneArrow

/-!
# Representations of a loop are large

For the matrices `A`, `D` of a loop the bound holds where the corner blocks of `D` are invertible,
and by the twist where those of `D A⁻¹` are.  The corner minors of these two matrices are coprime.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FurtherTheory.QuiverAzumaya

open Matrix TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
  ShortProofs.QuiverFinite ShortProofs.QuiverMoment

/-- The two matrices of a loop. -/
def loopFamily {B : Type*} {N : ℕ} (A D : Matrix (Fin N) (Fin N) B) :
    oneLoop.MatrixFamily (fun _ => N) B
  | .inl _ => A
  | .inr _ => D

section Coordinates

variable {N : ℕ}

/-- The first matrix of coordinates of a loop. -/
abbrev loopFst (N : ℕ) : Matrix (Fin N) (Fin N) (FramedCoordinateRing ℂ oneLoop fun _ => N) :=
  FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inl 0)

/-- The second matrix of coordinates of a loop. -/
abbrev loopSnd (N : ℕ) : Matrix (Fin N) (Fin N) (FramedCoordinateRing ℂ oneLoop fun _ => N) :=
  FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inr 0)

/-- The first matrix of coordinates is invertible. -/
theorem isUnit_loopFst : IsUnit (loopFst N) := by
  have h := (isUnit_framedFactors (Q := oneLoop) (d := fun _ => N) 0).1
  rwa [sourceFactor, dif_pos rfl] at h

/-- The second matrix of coordinates is invertible. -/
theorem isUnit_loopSnd : IsUnit (loopSnd N) := by
  have h := (isUnit_framedFactors (Q := oneLoop) (d := fun _ => N) 0).2
  rwa [targetFactor, dif_pos rfl] at h

/-- Two invertible matrices over a commutative algebra are the values of the coordinates. -/
theorem exists_map_loopFst {B : Type*} [CommRing B] [Algebra ℂ B] {A D : Matrix (Fin N) (Fin N) B}
    (hA : IsUnit A) (hD : IsUnit D) :
    ∃ φ : (FramedCoordinateRing ℂ oneLoop fun _ => N) →ₐ[ℂ] B,
      (loopFst N).map φ = A ∧ (loopSnd N).map φ = D := by
  have hs : ∀ e, IsUnit (sourceFactor (1 : ℂ) (loopFamily A D) e) := fun e => by
    rw [sourceFactor, dif_pos rfl]
    exact hA
  have ht : ∀ e, IsUnit (targetFactor (1 : ℂ) (loopFamily A D) e) := fun e => by
    rw [targetFactor, dif_pos rfl]
    exact hD
  exact ⟨framedHom (loopFamily A D) hs ht,
    Matrix.ext fun i j => framedHom_gen (loopFamily A D) hs ht (.inl 0) i j,
    Matrix.ext fun i j => framedHom_gen (loopFamily A D) hs ht (.inr 0) i j⟩

/-- The corner minors of the second matrix and of the twisted one are coprime. -/
theorem cornerMinors_dvd_of_dvd_mul {c : FramedCoordinateRing ℂ oneLoop fun _ => N}
    (h₀ : cornerMinors (loopSnd N * (loopFst N)⁻¹) ≠ 0)
    (h : cornerMinors (loopSnd N) ∣ cornerMinors (loopSnd N * (loopFst N)⁻¹) * c) :
    cornerMinors (loopSnd N) ∣ c := by
  let Z := FramedCoordinateRing ℂ oneLoop fun _ => N
  let ι₁ : Z →ₐ[ℂ] Z ⊗[ℂ] Z := Algebra.TensorProduct.includeLeft
  let ι₂ : Z →ₐ[ℂ] Z ⊗[ℂ] Z := Algebra.TensorProduct.includeRight
  have hA := (isUnit_iff_isUnit_det _).1 (isUnit_loopFst (N := N))
  have hD := (isUnit_iff_isUnit_det _).1 (isUnit_loopSnd (N := N))
  have hD₁ : IsUnit (ι₁.mapMatrix (loopSnd N)) := isUnit_loopSnd.map _
  have hE : IsUnit (ι₂.mapMatrix (loopFst N * (loopSnd N)⁻¹)) :=
    (isUnit_loopFst.mul (isUnit_nonsing_inv_iff.2 isUnit_loopSnd)).map _
  obtain ⟨φ, h₁, h₂⟩ := exists_map_loopFst (hE.mul hD₁) hD₁
  have h₃ : φ.mapMatrix (loopSnd N * (loopFst N)⁻¹) =
      ι₂.mapMatrix (loopSnd N * (loopFst N)⁻¹) := by
    refine (isUnit_loopFst.map φ.mapMatrix).mul_right_cancel ?_
    rw [← map_mul, nonsing_inv_mul_cancel_right _ _ hA]
    refine h₂.trans ?_
    refine Eq.trans ?_ (congrArg (ι₂.mapMatrix (loopSnd N * (loopFst N)⁻¹) * ·) h₁.symm)
    rw [← mul_assoc, ← map_mul, mul_assoc (loopSnd N), nonsing_inv_mul_cancel_left _ _ hA,
      mul_nonsing_inv _ hD, map_one, one_mul]
  refine dvd_of_dvd_mul_of_split φ (fun c => ?_) ?_ ?_ h₀ h
  · let m : Z ⊗[ℂ] Z →ₐ[ℂ] Z := Algebra.TensorProduct.lmul' ℂ
    have m₁ : ∀ M : Matrix (Fin N) (Fin N) Z, m.mapMatrix (ι₁.mapMatrix M) = M := fun M =>
      Matrix.ext fun i j => mul_one (M i j : Z)
    have m₂ : ∀ M : Matrix (Fin N) (Fin N) Z, m.mapMatrix (ι₂.mapMatrix M) = M := fun M =>
      Matrix.ext fun i j => one_mul (M i j : Z)
    have e₁ : m.mapMatrix (φ.mapMatrix (loopFst N)) = loopFst N := by
      refine (congrArg m.mapMatrix h₁).trans ?_
      rw [map_mul, m₁, m₂, nonsing_inv_mul_cancel_right _ _ hD]
    have e₂ : m.mapMatrix (φ.mapMatrix (loopSnd N)) = loopSnd N := (congrArg m.mapMatrix h₂).trans
      (m₁ _)
    refine DFunLike.congr_fun (f := m.comp φ) (g := AlgHom.id ℂ Z)
      (framed_algHom_ext fun x i j => ?_) c
    rcases x with e | e <;> obtain rfl := Subsingleton.elim 0 e
    exacts [congrFun (congrFun e₁ i) j, congrFun (congrFun e₂ i) j]
  · exact (map_cornerMinors φ.toRingHom _).trans
      ((congrArg cornerMinors h₂).trans (map_cornerMinors ι₁.toRingHom _).symm)
  · exact (map_cornerMinors φ.toRingHom _).trans
      ((congrArg cornerMinors h₃).trans (map_cornerMinors ι₂.toRingHom _).symm)

end Coordinates

section Twist

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- The images of the inverse of the generating matrix are right inverses. -/
theorem map_reflGen_mul (f : ReflectionAlgebra q N →ₐ[k] B) :
    (reflGen q N).map f * (reflInv q N).map f = 1 := by
  rw [← Matrix.map_mul, (isReflection_reflGen q).2.1, map_one_matrix]

/-- The images of the inverse of the generating matrix are left inverses. -/
theorem map_reflInv_mul (f : ReflectionAlgebra q N →ₐ[k] B) :
    (reflInv q N).map f * (reflGen q N).map f = 1 := by
  rw [← Matrix.map_mul, (isReflection_reflGen q).2.2, map_one_matrix]

/-- The twisted matrix is an image of the generating matrix of the reflection algebra. -/
theorem exists_twistHom {fA fD : ReflectionAlgebra q N →ₐ[k] B}
    (h : IsLoopPair q ((reflGen q N).map fA) ((reflGen q N).map fD)) :
    ∃ fX : ReflectionAlgebra q N →ₐ[k] B,
      (reflGen q N).map fX = (reflGen q N).map fD * (reflInv q N).map fA :=
  ⟨reflectionLift _ ((reflGen q N).map fA * (reflInv q N).map fD)
    (isLoopPair_mul_inv h (map_reflGen_mul fA) (map_reflInv_mul fA)).dd
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((reflInv q N).map fA), map_reflInv_mul,
      Matrix.one_mul, map_reflGen_mul])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((reflInv q N).map fD), map_reflInv_mul,
      Matrix.one_mul, map_reflGen_mul]), Matrix.ext fun i j => reflectionLift_gen _ _ _ i j⟩

/-- **A representation of a loop is large** if the corner blocks of its moment matrix and of its
second matrix, or of the twisted one, are invertible. -/
theorem le_finrank_of_loopHoms {k : Type} [Field k] {q : kˣ} {ℓ s : ℕ} (hE : HasLargeEdges ℓ q N N)
    (hq : q ^ (2 * s + 1) = 1) (hc : (q : k) - ↑q⁻¹ ≠ 0) {W : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Nontrivial W] {fA fD fX : ReflectionAlgebra q N →ₐ[k] Module.End k W}
    (h : IsLoopPair q ((reflGen q N).map fA) ((reflGen q N).map fD))
    (hX : (reflGen q N).map fX = (reflGen q N).map fD * (reflInv q N).map fA)
    (h₀ : HasCorners ((reflGen q N).map fD) ∨ HasCorners ((reflGen q N).map fX))
    (hμ : HasCorners ((reflGen q N).map fD * (reflInv q N).map fA * (reflInv q N).map fD *
      (reflGen q N).map fA)) : ℓ ^ (N * N) ≤ Module.finrank k W := by
  have a₁ := map_reflGen_mul fA
  have a₂ := map_reflInv_mul fA
  rcases h₀ with h₀ | h₀
  · exact le_finrank_of_loop hE hq hc h a₁ a₂ (map_reflGen_mul fD) (map_reflInv_mul fD) h₀ hμ
  · refine le_finrank_of_loop hE hq hc (hX ▸ isLoopPair_mul_inv h a₁ a₂) a₁ a₂ (map_reflGen_mul fX)
      (map_reflInv_mul fX) h₀ ?_
    have e : (reflInv q N).map fX = (reflGen q N).map fA * (reflInv q N).map fD := by
      refine left_inv_eq_right_inv (map_reflInv_mul fX) ?_
      rw [hX, Matrix.mul_assoc, ← Matrix.mul_assoc ((reflInv q N).map fA), a₂, Matrix.one_mul,
        map_reflGen_mul]
    rw [e, hX, Matrix.mul_assoc (_ * _) ((reflInv q N).map fA),
      ← Matrix.mul_assoc ((reflInv q N).map fA), a₂, Matrix.one_mul]
    exact hμ

end Twist

variable {q : ℂˣ} {ℓ N : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The matrices of a loop in its localised algebra, with their matrices of `ℓ`-th powers. -/
theorem exists_loopHoms :
    ∃ fA fD fX : ReflectionAlgebra q N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N,
      IsLoopPair q ((reflGen q N).map fA) ((reflGen q N).map fD) ∧
        (reflGen q N).map fX = (reflGen q N).map fD * (reflInv q N).map fA ∧
        DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => N) 0 =
          (reflGen q N).map fD * (reflInv q N).map fA * (reflInv q N).map fD *
            (reflGen q N).map fA ∧
        (reflectionCoeff q N ℓ).map fD =
          (loopSnd N).map (frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq) ∧
        (reflectionCoeff q N ℓ).map fX =
          (loopSnd N * (loopFst N)⁻¹).map (frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq) := by
  let F := frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq
  have hG := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneLoop)
    (d := fun _ => N)
  obtain ⟨fA, fD, hA, hD, hCA, hCD⟩ := (isPowerFamily_frobeniusEmbedding (Q := oneLoop)
    (d := fun _ => N) hℓ hℓ1 hq).loop 0 rfl
  replace hCA : (reflectionCoeff q N ℓ).map fA = (loopFst N).map F := hCA.trans (dif_pos rfl)
  have hAD : IsLoopPair q ((reflGen q N).map fA) ((reflGen q N).map fD) := by
    rw [hA, hD, sourceFactor, dif_pos rfl, targetFactor, dif_pos rfl]
    exact hG.loop 0 rfl
  rw [targetFactor, dif_pos rfl] at hCD
  obtain ⟨fX, hfX⟩ := exists_twistHom hAD
  refine ⟨fA, fD, fX, hAD, hfX, ?_, hCD, ?_⟩
  · refine (DetLocalizedQuantumQuiverAlgebra.momentMap_eq (Q := oneLoop) q _).trans ?_
    refine (momentProduct_of_forall_eq (Q := oneLoop) _ _ _ _ 0
      fun e => Subsingleton.elim e 0).trans ?_
    have e₁ := left_inv_eq_right_inv (hG.mul_source 0) (hA ▸ map_reflGen_mul fA)
    have e₂ := left_inv_eq_right_inv (hG.mul_target 0) (hD ▸ map_reflGen_mul fD)
    rw [arrowMoment, dif_pos rfl, dif_pos rfl, ← e₁, ← e₂, hA, hD]
    rfl
  · have e₁ : (reflectionCoeffInv q N ℓ).map fA * (loopFst N).map F = 1 := by
      rw [← hCA, ← Matrix.map_mul, reflectionCoeffInv_mul hq hℓ hℓ1, map_one_matrix]
    have e₂ : (loopFst N).map F * (loopFst N)⁻¹.map F = 1 := by
      rw [← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 isUnit_loopFst),
        map_one_matrix]
    rw [map_reflectionCoeff_twist hq hℓ hℓ1 fA fD fX hAD hfX, left_inv_eq_right_inv e₁ e₂,
      Matrix.map_mul]
    exact congrArg (· * _) hCD

include hℓ hℓ1 hq in
/-- **Representations of a loop are large.** -/
theorem hasLargeLoops (hE : HasLargeEdges ℓ q N N) : HasLargeLoops ℓ q N := by
  obtain ⟨φ, h₁, h₂⟩ := exists_map_loopFst (N := N) (B := ℂ) isUnit_one isUnit_one
  have hφ : ∀ {T : Matrix (Fin N) (Fin N) (FramedCoordinateRing ℂ oneLoop fun _ => N)},
      T.map φ = 1 → cornerMinors T ≠ 0 := fun {T} hT h => by
    have e := map_cornerMinors φ.toRingHom T
    rw [h, map_zero] at e
    exact (isUnit_cornerMinors.2 ((congrArg HasCorners hT).mpr hasCorners_one)).ne_zero e.symm
  have h₃ : (loopSnd N * (loopFst N)⁻¹).map φ = 1 := by
    have e := congrArg φ.mapMatrix (nonsing_inv_mul_cancel_right _ (loopSnd N)
      ((isUnit_iff_isUnit_det _).1 isUnit_loopFst))
    rw [map_mul] at e
    exact (mul_one _).symm.trans ((congrArg (_ * ·) h₁.symm).trans (e.trans h₂))
  have hZ : HasLargeModules ℓ q oneLoop fun _ => N := by
    refine hasLargeModules_of_coprime hℓ hℓ1 hq (f := cornerMinors (loopSnd N))
      (g := cornerMinors (loopSnd N * (loopFst N)⁻¹)) (hφ h₂)
      (fun c => cornerMinors_dvd_of_dvd_mul (hφ h₃)) fun r ρ x hr hx hc hfg => ?_
    have : NeZero r := ⟨hr⟩
    let π := Matrix.toLinAlgEquiv'.toAlgHom.comp ρ
    have hπ : ∀ z, π (frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq z) =
        algebraMap ℂ _ (x z) := fun z =>
      (congrArg Matrix.toLinAlgEquiv' (hx z)).trans (Matrix.toLinAlgEquiv'.commutes (x z))
    obtain ⟨fA, fD, fX, hAD, hX, hμ, hCD, hCX⟩ := exists_loopHoms (N := N) hℓ hℓ1 hq
    have hT : ∀ {T : Matrix (Fin N) (Fin N) (FramedCoordinateRing ℂ oneLoop fun _ => N)},
        x (cornerMinors T) ≠ 0 → HasCorners (T.map x) := fun hT =>
      isUnit_cornerMinors.1 (isUnit_iff_ne_zero.2 ((map_cornerMinors x.toRingHom _).symm ▸ hT))
    have hq₀ : (q : ℂ) - ↑q⁻¹ ≠ 0 := sub_ne_zero.2 fun h => by
      have e : (q : ℂ) ^ 2 = 1 := (sq (q : ℂ)).trans ((congrArg _ h).trans q.mul_inv)
      have := Nat.le_of_dvd two_pos ((hq.pow_eq_one_iff_dvd 2).1 e)
      grind
    obtain ⟨s, hs⟩ := hℓ
    rw [Fin.sum_univ_one, ← Module.finrank_fin_fun ℂ (n := r)]
    refine le_finrank_of_loopHoms (s := s) (fA := π.comp fA) (fD := π.comp fD) (fX := π.comp fX) hE
      (Units.ext ((Units.val_pow_eq_pow_val _ _).trans (hs ▸ hq.pow_eq_one))) hq₀
      (isLoopPair_map hAD π) ((congrArg (·.map π) hX).trans Matrix.map_mul)
      (hfg.imp (fun h => (hasCorners_comp_iff _ hℓ1 hq hπ hCD).2 (hT h)) fun h =>
        (hasCorners_comp_iff _ hℓ1 hq hπ hCX).2 (hT h)) ?_
    have e := (hc 0).map Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom
    rw [hμ] at e
    simp only [Matrix.map_mul] at e
    exact e
  intro W _ _ _ _ A D A' D' h h₁ h₂ h₃ h₄ hμ
  have hs : ∀ e, sourceFactor ((q : ℂ) - ↑q⁻¹) (loopFamily A D) e = A := fun e => dif_pos rfl
  have ht : ∀ e, targetFactor ((q : ℂ) - ↑q⁻¹) (loopFamily A D) e = D := fun e => dif_pos rfl
  have key := hZ W (loopFamily A D) (fun _ => A') (fun _ => D')
    { loop := fun _ _ => h
      edge := fun _ he => absurd rfl he
      braid := fun x y hxy => absurd (Subsingleton.elim (α := Fin 1) _ _) hxy.ne
      source_mul := fun e => (congrArg (· * A') (hs e)).trans h₁
      mul_source := fun e => (congrArg (A' * ·) (hs e)).trans h₂
      target_mul := fun e => (congrArg (· * D') (ht e)).trans h₃
      mul_target := fun e => (congrArg (D' * ·) (ht e)).trans h₄ } fun v => by
    obtain rfl := Subsingleton.elim 0 v
    have e := momentProduct_of_forall_eq (Q := oneLoop) ((q : ℂ) - ↑q⁻¹) (loopFamily A D)
      (fun _ => A') (fun _ => D') 0 fun e => Subsingleton.elim e 0
    rw [arrowMoment, dif_pos rfl, dif_pos rfl, hs, ht] at e
    exact (congrArg HasCorners e).mpr hμ
  rwa [Fin.sum_univ_one] at key

end FurtherTheory.QuiverAzumaya

end
