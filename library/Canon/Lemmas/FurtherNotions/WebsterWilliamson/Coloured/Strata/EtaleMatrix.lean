import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.MatrixForm
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SmoothFunctions

/-!
# The local form of matrices on a smooth scheme

## Main result

* `Algebra.IsSmoothAt.exists_etale_matrix`
-/

open Matrix MvPolynomial

universe u

/-- **The local form of matrices on a smooth scheme.** Let there be derivations at a point that take
arbitrary values at the entries of finitely many matrices, up to multiples of the matrices. Then
there are étale coordinates near the point, such that each matrix is equivalent to a block matrix:
one block is the identity matrix, and the entries of the other one are some of the coordinates,
which vanish at the point. -/
theorem Algebra.IsSmoothAt.exists_etale_matrix {F A ι : Type u} [CommRing F] [CommRing A]
    [Algebra F A] [Finite ι] [Algebra.FinitePresentation F A] (P : Ideal A) [P.IsPrime]
    [Algebra.IsSmoothAt F P] {m : ι → Type*} [∀ t, Fintype (m t)] [∀ t, DecidableEq (m t)]
    (M : ∀ t, Matrix (m t) (m t) A)
    (h : ∀ N : ∀ t, Matrix (m t) (m t) P.ResidueField, ∃ d : Derivation F A P.ResidueField,
      ∀ t, ∃ X Y : Matrix (m t) (m t) P.ResidueField, (M t).map d =
        N t + X * (M t).map (algebraMap A P.ResidueField) +
          (M t).map (algebraMap A P.ResidueField) * Y) :
    ∃ (r s : ι → ℕ) (e : ∀ t, m t ≃ Fin (r t) ⊕ Fin (s t)) (g : A) (n : ℕ)
      (φ : MvPolynomial (Fin n ⊕ Σ t, Fin (s t) × Fin (s t)) F →ₐ[F] Localization.Away g),
      g ∉ P ∧ φ.toRingHom.Etale ∧ (∀ i, φ (X (.inr i)) ∈ P.map (algebraMap A _)) ∧
        ∀ t, ∃ U V : (Matrix (m t) (m t) (Localization.Away g))ˣ, (M t).map (algebraMap A _) =
          U.1 * (fromBlocks 1 0 0 (.of fun i j ↦ φ (X (.inr ⟨t, i, j⟩)))).submatrix (e t) (e t) *
            V.1 := by
  let f := algebraMap A P.ResidueField
  have hf {x : A} (hx : x ∉ P) : IsUnit (f x) :=
    isUnit_iff_ne_zero.2 (Ideal.algebraMap_residueField_eq_zero.not.2 hx)
  let s (t) := Fintype.card (m t) - ((M t).map f).rank
  choose e U V c E hU hV hc hE h' using fun t ↦ (M t).exists_mul_mul_eq_smul_submatrix P
  let E' (i : Σ t, Fin (s t) × Fin (s t)) : A := E i.1 i.2.1 i.2.2
  have hE' (v : (Σ t, Fin (s t) × Fin (s t)) → P.ResidueField) :
      ∃ d : Derivation F A P.ResidueField, ∀ i, d (E' i) = v i := by
    have hU' (t) : IsUnit ((U t).map f) := isUnit_map f (hf (hU t))
    have hV' (t) : IsUnit ((V t).map f) := isUnit_map f (hf (hV t))
    obtain ⟨d, hd⟩ := h fun t ↦ f (c t) • ((hU' t).unit⁻¹.1 *
      (fromBlocks 0 0 0 (.of fun i j ↦ v ⟨t, i, j⟩)).submatrix (e t) (e t) * (hV' t).unit⁻¹.1)
    refine ⟨d, fun ⟨t, i, j⟩ ↦ ?_⟩
    obtain ⟨X, Y, hXY⟩ := hd t
    have h₁ := mul_derivation_eq_of_mul_mul_eq_smul d (h' t)
      (fun i j ↦ Ideal.algebraMap_residueField_eq_zero.2 (hE t i j)) (hU' t) (hV' t) hXY i j
    refine (hf (hc t)).mul_left_cancel (h₁.trans ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (hU' t).mul_val_inv, Matrix.one_mul, Matrix.mul_assoc, (hV' t).val_inv_mul, Matrix.mul_one]
    simp [f]
  obtain ⟨g, hg, n, φ, hφ, hφ'⟩ := IsSmoothAt.exists_etale_of_derivation (F := F) P E' hE'
  have := Fintype.ofFinite ι
  let G := ∏ t, (U t).det * (V t).det * c t
  let B₁ := Localization.Away g
  let B := Localization.Away (algebraMap A B₁ G)
  have : IsLocalization.Away (g * G) B := IsLocalization.Away.mul' B₁ B g G
  let ψ : B ≃ₐ[A] Localization.Away (g * G) := IsLocalization.algEquiv (.powers (g * G)) _ _
  let C := Localization.Away (g * G)
  let φ' := (ψ.restrictScalars F).toAlgHom.comp ((IsScalarTower.toAlgHom F B₁ B).comp φ)
  have hφ'' (i) : φ' (X (.inr i)) = algebraMap A C (E' i) := by
    refine (congrArg (fun x ↦ ψ (algebraMap B₁ B x)) (hφ' i)).trans ?_
    rw [← IsScalarTower.algebraMap_apply A B₁ B]
    exact ψ.commutes _
  have hC (t) : IsUnit (algebraMap A C (U t).det) ∧ IsUnit (algebraMap A C (V t).det) ∧
      IsUnit (algebraMap A C (c t)) := by
    have h₁ : (U t).det * (V t).det * c t ∣ g * G :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)).mul_left _
    have h₂ := isUnit_of_dvd_unit (map_dvd (algebraMap A C) h₁)
      (IsLocalization.Away.algebraMap_isUnit (g * G))
    rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at h₂
    exact ⟨h₂.1.1, h₂.1.2, h₂.2⟩
  refine ⟨_, s, e, g * G, n, φ', ?_, ?_, fun i ↦ ?_, fun t ↦ ?_⟩
  · refine Ideal.IsPrime.mul_notMem ‹_› hg fun h₁ ↦ ?_
    obtain ⟨t, -, ht⟩ := Ideal.IsPrime.prod_mem_iff.1 h₁
    exact Ideal.IsPrime.mul_notMem ‹_› (Ideal.IsPrime.mul_notMem ‹_› (hU t) (hV t)) (hc t) ht
  · have h₁ : (algebraMap B₁ B).Etale := RingHom.etale_algebraMap.2
      (.of_isLocalizationAway (algebraMap A B₁ G))
    have h₂ : ψ.toRingEquiv.toRingHom.Etale := .of_bijective ψ.bijective
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _ hφ h₁) h₂
  · rw [hφ'']
    exact Ideal.mem_map_of_mem _ (hE _ _ _)
  · obtain ⟨u, hu⟩ := isUnit_map _ (hC t).1
    obtain ⟨v, hv⟩ := isUnit_map _ (hC t).2.1
    obtain ⟨c', hc'⟩ := (hC t).2.2
    refine ⟨c' • u⁻¹, v⁻¹, ?_⟩
    have h₁ : u.1 * (M t).map (algebraMap A C) * v.1 = c'.1 • (fromBlocks 1 0 0
        (.of fun i j ↦ φ' (X (.inr ⟨t, i, j⟩)))).submatrix (e t) (e t) := by
      rw [hu, hv, hc', ← Matrix.map_mul, ← Matrix.map_mul, h' t]
      refine ext fun i j ↦ (map_mul _ _ _).trans (congrArg (algebraMap A C (c t) * ·) ?_)
      obtain ⟨i, rfl⟩ := (e t).symm.surjective i
      obtain ⟨j, rfl⟩ := (e t).symm.surjective j
      cases i <;> cases j <;> simp [hφ'', E', one_apply, apply_ite (algebraMap A C)]
    rw [Units.val_smul, Matrix.smul_mul, Matrix.smul_mul, Units.smul_def, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← h₁, ← Matrix.mul_assoc, Units.inv_mul_cancel_left,
      Units.mul_inv_cancel_right]
