import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Retracts of factorizations without corrections

Between factorizations without corrections, pointwise linear maps that commute with the group, the
parity and the differentials are maps, and pointwise homotopies are homotopies.  So a pointwise
deformation retract is an isomorphism up to homotopy.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

namespace BorelSpace

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {L : S.Point → W →ₗ[ℂ] W'}

/-- An even field without corrections acts pointwise. -/
theorem act_single_empty_of_even (hσ : ∀ w, σ (σ w) = w) (heven : ∀ z w, σ' (L z w) = L z (σ w))
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (Forms.single ∅ L) m = fun T z => L z (m T z) := by
  rw [act, Forms.single_empty_mul]
  funext T z
  have h : ∀ k : ℕ, (conjParity σ σ' ^ k) (L z) = L z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      exact LinearMap.ext fun w => by simp [heven, hσ]
  simp [h]

/-- A field without corrections is homogeneous if it is so at every point. -/
theorem isHomogeneous_single_empty {p : ℤ}
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W')
    (hpar : ∀ z w, σ' (L z w) = (-1 : ℂ) ^ p • L z (σ w))
    (hweight : ∀ (s : StrongGroup G n ℓ) z w,
      L (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
        (s.2.2.2 : ℂ) ^ p • ρ' (strongIncl G n ℓ s) (L z w)) :
    S.IsHomogeneous ρ σ ρ' σ' p (Forms.single ∅ L) where
  regular T w := by
    by_cases h : T = ∅
    · subst h; simpa [Forms.single_apply_self] using hreg w
    · simp only [Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : T = ∅
    · subst h; simp [Forms.single_apply_self, hpar]
    · simp [Forms.single_apply_ne h]
  equivariant s T z w := by
    by_cases h : T = ∅
    · subst h; simp [Forms.single_apply_self, hweight]
    · simp [Forms.single_apply_ne h]

/-- An equivariant pointwise operator commutes with the Chevalley–Eilenberg differential. -/
theorem ceOn_pointwise (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W')
    (hL : ∀ (a : Root n ℓ) t z w, L (rootSubgroup (G := G) a t • z)
      (ρ (rootSubgroup (G := G) a t) w) = ρ' (rootSubgroup (G := G) a t) (L z w))
    (K : Finset (Fin ℓ)) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.ceOn ρ' K (fun T z => L z (m T z)) = fun T z => L z (S.ceOn ρ K m T z) := by
  have e := Forms.signedMap_signedMap (I := Root n ℓ)
    (fun _ : S.Point => (LinearMap.id : W' →ₗ[ℂ] W')) L
  have h := ceOn_signedMap hρ' hρ' (L := fun _ => LinearMap.id) (fun w => const_mem_regularMaps w)
    (fun _ _ _ _ => rfl) K (signedMap_mem_cochains hreg hm)
  rw [e m, ceOn_signedMap hρ hρ' hreg hL K hm, Forms.signedMap_neg, neg_neg, e] at h
  exact h

end BorelSpace

namespace EquivariantFactorization

variable {F : S.Point → ℂ} {split : Bool} {X Y : EquivariantFactorization S F true split}

/-- The total of a factorization without corrections. -/
theorem total_eq_of_strict (hX : ∀ T, T ≠ ∅ → X.diff T = 0)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    X.total m = S.ce X.rep m + Forms.signedMap (X.diff ∅) m := by
  have e : X.diff = Forms.single ∅ (X.diff ∅) := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self]
    · rw [hX T hT, Forms.single_apply_ne hT]
  rw [total, BorelSpace.totalOp, e, BorelSpace.act_single_empty X.sign_sign fun z w => ?_,
    Forms.single_apply_self]
  simpa using X.homogeneous.parity ∅ z w

/-- Pointwise even linear maps that commute with the group and the differentials. -/
def strictHom (hX : ∀ T, T ≠ ∅ → X.diff T = 0) (hY : ∀ T, T ≠ ∅ → Y.diff T = 0)
    (L : S.Point → X.carrier →ₗ[ℂ] Y.carrier)
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring Y.carrier)
    (heven : ∀ z w, Y.sign (L z w) = L z (X.sign w))
    (hL : ∀ g z w, L (g • z) (X.rep g w) = Y.rep g (L z w))
    (hcomm : ∀ z w, L z (X.diff ∅ z w) = Y.diff ∅ z (L z w)) : X ⟶ Y where
  field := Forms.single ∅ L
  homogeneous := BorelSpace.isHomogeneous_single_empty hreg (by simpa using heven)
    fun s z w => by simpa using hL (strongIncl G n ℓ s) z w
  comm m hm := by
    have hc := BorelSpace.ceOn_pointwise X.rational Y.rational hreg
      (fun a t => hL (rootSubgroup (G := G) a t)) Finset.univ hm
    rw [BorelSpace.act_single_empty_of_even X.sign_sign heven,
      BorelSpace.act_single_empty_of_even X.sign_sign heven, total_eq_of_strict hX,
      total_eq_of_strict hY, BorelSpace.ce, BorelSpace.ce, hc]
    funext T z
    simp [Forms.signedMap, hcomm]

/-- A pointwise deformation retract is an isomorphism up to homotopy. -/
theorem nonempty_iso_of_strictRetract (hX : ∀ T, T ≠ ∅ → X.diff T = 0) (p : X ⟶ Y) (i : Y ⟶ X)
    {P : S.Point → X.carrier →ₗ[ℂ] Y.carrier} {I : S.Point → Y.carrier →ₗ[ℂ] X.carrier}
    (hP : p.field = Forms.single ∅ P) (hI : i.field = Forms.single ∅ I)
    (hPI : ∀ z w, P z (I z w) = w) (h : S.Point → X.carrier →ₗ[ℂ] X.carrier)
    (hreg : ∀ w, (fun z => h z w) ∈ regularMaps S.ring X.carrier)
    (hodd : ∀ z w, X.sign (h z w) = -h z (X.sign w))
    (hh : ∀ g z w, h (g • z) (X.rep g w) = (g.2.2.2 : ℂ)⁻¹ • X.rep g (h z w))
    (hIP : ∀ z w, w - I z (P z w) = X.diff ∅ z (h z w) + h z (X.diff ∅ z w)) :
    Nonempty ((CategoryTheory.Quotient.functor homotopic).obj X ≅
      (CategoryTheory.Quotient.functor homotopic).obj Y) := by
  have hPe : ∀ z w, Y.sign (P z w) = P z (X.sign w) := fun z w => by
    simpa [hP, Forms.single_apply_self] using p.homogeneous.parity ∅ z w
  have hIe : ∀ z w, X.sign (I z w) = I z (Y.sign w) := fun z w => by
    simpa [hI, Forms.single_apply_self] using i.homogeneous.parity ∅ z w
  have hpi : i ≫ p = 𝟙 Y := Hom.ext (by
    rw [comp_field, id_field, hP, hI, BorelSpace.compField, Forms.single_empty_mul]
    funext T z
    by_cases hT : T = ∅
    · subst hT
      refine LinearMap.ext fun w => ?_
      simpa [BorelSpace.idField, Forms.single_apply_self] using hPI z w
    · simp [BorelSpace.idField, Forms.single_apply_ne hT])
  have hip : homotopic (𝟙 X) (p ≫ i) := by
    refine ⟨Forms.single ∅ h, BorelSpace.isHomogeneous_single_empty hreg (by simpa using hodd)
      (fun s z w => by
        rw [hh, zpow_neg_one]
        rfl), fun m hm => ?_⟩
    have hc := BorelSpace.ceOn_signedMap X.rational X.rational hreg
      (fun a t z w => by
        rw [hh]
        simp [rootSubgroup]) Finset.univ hm
    rw [BorelSpace.sub_act, comp_field, BorelSpace.act_compField Y.sign_sign, id_field,
      BorelSpace.act_idField X.sign_sign, hP, hI,
      BorelSpace.act_single_empty_of_even X.sign_sign hPe,
      BorelSpace.act_single_empty_of_even Y.sign_sign hIe,
      BorelSpace.act_single_empty X.sign_sign hodd, BorelSpace.act_single_empty X.sign_sign hodd,
      total_eq_of_strict hX, total_eq_of_strict hX, BorelSpace.ce, hc, Forms.signedMap_add,
      Forms.signedMap_signedMap, Forms.signedMap_signedMap]
    funext T z
    have := hIP z (m T z)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, this, BorelSpace.ce]
    abel
  exact ⟨⟨(CategoryTheory.Quotient.functor _).map p, (CategoryTheory.Quotient.functor _).map i,
    ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      (CategoryTheory.Quotient.sound _ (homotopic_symm hip)),
    ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans (congrArg _ hpi)⟩⟩

end EquivariantFactorization

end MatrixFactorization
