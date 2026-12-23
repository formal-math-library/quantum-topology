import Canon.Lemmas.FurtherTheory.EquivariantSplitting.ConeInverse

/-!
# The representation on forms on the unipotent radical

The forms on the unipotent radical with values in a representation of `G × B^ℓ × T_sc` are a
rational representation again: the unipotent radical acts by right translations, and
`G × T^ℓ × T_sc` by conjugation and through the values.

## Main definitions

* `FurtherTheory.EquivariantSplitting.coindRep`: the representation on these forms.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  (hR : IsAlgebraicGroup R₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}

theorem rightMove_one (u : unipotents G n ℓ) : rightMove 1 u = u :=
  Subtype.ext (by rw [coe_rightMove, map_one, inv_one, one_mul, mul_one])

theorem rightMove_mul (h h' : EquivGroup G n ℓ) (u : unipotents G n ℓ) :
    rightMove (h * h') u = rightMove h' (rightMove h u) :=
  Subtype.ext (by
    rw [coe_rightMove, coe_rightMove, coe_rightMove, map_mul]
    group)

/-- The action of the group on the forms on the unipotent radical. -/
def coindRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    Representation ℂ (EquivGroup G n ℓ) ((unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) where
  toFun h := (pullForm (fun a => (rootWeight G a (torusPart h) : ℂ))
    (fun u : unipotents G n ℓ => rightMove h u) (ρ (torusProj h))).restrict fun _ hm =>
      pullForm_mem_cochains (S := unipotentSpace (n := n) (ℓ := ℓ) hR)
        (Q := unipotentSpace (n := n) (ℓ := ℓ) hR)
        (fun _ ha => section_mem_of_mem_prodRing (rightMove_mem_prodRing (R₀ := R₀) ha) h) _ _ hm
  map_one' := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun u => by
    show (∏ a ∈ T, (rootWeight G a (torusPart 1) : ℂ)) •
      ρ (torusProj 1) (m.1 T (rightMove 1 u)) = m.1 T u
    rw [rightMove_one]
    simp)
  map_mul' h h' := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun u => by
    show (∏ a ∈ T, (rootWeight G a (torusPart (h * h')) : ℂ)) •
        ρ (torusProj (h * h')) (m.1 T (rightMove (h * h') u)) =
      (∏ a ∈ T, (rootWeight G a (torusPart h) : ℂ)) • ρ (torusProj h)
        ((∏ a ∈ T, (rootWeight G a (torusPart h') : ℂ)) •
          ρ (torusProj h') (m.1 T (rightMove h' (rightMove h u))))
    simp only [rightMove_mul, map_mul, Units.val_mul, Finset.prod_mul_distrib, map_smul, smul_smul,
      Module.End.mul_apply])

theorem coindRep_apply (ρ : Representation ℂ (EquivGroup G n ℓ) W) (h : EquivGroup G n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    (coindRep hR ρ h m).1 = pullForm (fun a => (rootWeight G a (torusPart h) : ℂ))
      (fun u : unipotents G n ℓ => rightMove h u) (ρ (torusProj h)) m.1 :=
  rfl

theorem rootSubgroup_mul_torusProj (g : EquivGroup G n ℓ) (a : Root n ℓ) (t : ℂ) :
    rootSubgroup (G := G) a t * torusProj g = torusProj g * rootSubgroup a
      (((torusPart g).2.1 a.copy a.col : ℂ) * ((torusPart g).2.1 a.copy a.row : ℂ)⁻¹ * t) :=
  rootSubgroup_mul_strongIncl (torusPart g) a t

theorem rightMove_rootSubgroup (g : EquivGroup G n ℓ) (a : Root n ℓ) (t : ℂ)
    (u : unipotents G n ℓ) :
    rightMove g (leftMove (rootSubgroup a t) u) = leftMove (rootSubgroup a
      (((torusPart g).2.1 a.copy a.col : ℂ) * ((torusPart g).2.1 a.copy a.row : ℂ)⁻¹ * t))
        (rightMove g u) := by
  refine Subtype.ext ?_
  rw [coe_rightMove, coe_leftMove_rootSubgroup, coe_leftMove_rootSubgroup, coe_rightMove,
    ← mul_assoc, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * u.1 * g) (inv_mul_eq_iff_eq_mul.2 ?_)
  rw [← mul_assoc, ← rootSubgroup_mul_torusProj, mul_assoc, mul_inv_cancel, mul_one]

/-- The differential commutes with the action of the group, up to its weight. -/
theorem ceC_coindRep (hρ : IsRationalRep R₀ ρ) (g : EquivGroup G n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    ceC hρ (coindRep hR ρ g m) = (g.2.2.2 : ℂ) • coindRep hR ρ g (ceC hρ m) := by
  have h := pullForm_ceOn (S := unipotentSpace (n := n) (ℓ := ℓ) hR)
    (Q := unipotentSpace (n := n) (ℓ := ℓ) hR) (c := ((torusPart g).2.2.2 : ℂ)⁻¹)
    (θ := fun a => ((torusPart g).2.1 a.copy a.col : ℂ) *
      ((torusPart g).2.1 a.copy a.row : ℂ)⁻¹)
    (κ := fun a => (rootWeight G a (torusPart g) : ℂ))
    (φ := fun u : unipotents G n ℓ => rightMove g u) (L := ρ (torusProj g)) hρ hρ
    (fun a ha => section_mem_of_mem_prodRing (rightMove_mem_prodRing (R₀ := R₀) ha) g)
    (fun a => by simp [rootWeight, mul_comm]) (fun a j h₁ h₂ => by
      generalize torusPart g = s
      simp only [rootWeight, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
        Units.val_inv_eq_inv_val]
      field_simp) (rightMove_rootSubgroup g) (fun a t w => by
      rw [← Module.End.mul_apply, ← map_mul, ← rootSubgroup_mul_torusProj, map_mul,
        Module.End.mul_apply])
    Finset.univ m.2
  refine Subtype.ext ?_
  show (unipotentSpace (n := n) (ℓ := ℓ) hR).ceOn ρ _ (pullForm _ _ _ m.1) =
    _ • pullForm _ _ _ ((unipotentSpace (n := n) (ℓ := ℓ) hR).ceOn ρ _ m.1)
  rw [h, smul_smul]
  exact (one_smul ℂ _).symm.trans (congrArg (· • _) (mul_inv_cancel₀ (Units.ne_zero g.2.2.2)).symm)

theorem torusProj_mem_equivGroupRing {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun h : EquivGroup G n ℓ => f (torusProj h)) ∈ equivGroupRing R₀ n ℓ := by
  have hk : ∀ (h : EquivGroup G n ℓ) k, borelMat n ((torusProj h).2.1 k) =
      Matrix.diagonal fun i => borelMat n (h.2.1 k) i i := fun _ _ => rfl
  refine comp_mem_of_generators (fun a ha => ?_) (fun k i j => ?_) (fun k i => ?_)
    (fun f hf => ?_) hf
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  · simp_rw [hk]
    by_cases hij : i = j
    · subst hij
      simp_rw [Matrix.diagonal_apply_eq]
      exact entry_mem_equivGroupRing k i i
    · simp_rw [Matrix.diagonal_apply_ne _ hij]
      exact Subalgebra.zero_mem _
  · simp_rw [hk, Matrix.diagonal_apply_eq]
    exact inv_entry_mem_equivGroupRing k i
  · refine Algebra.subset_adjoin (Or.inr ?_)
    rcases hf with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem rootWeight_mem_equivGroupRing (a : Root n ℓ) :
    (fun h : EquivGroup G n ℓ => (rootWeight G a (torusPart h) : ℂ)) ∈ equivGroupRing R₀ n ℓ := by
  have e : (fun h : EquivGroup G n ℓ => (rootWeight G a (torusPart h) : ℂ)) =
      (fun h => borelMat n (h.2.1 a.copy) a.col a.col) *
        (fun h => (borelMat n (h.2.1 a.copy) a.row a.row)⁻¹) * fun h => (h.2.2.2 : ℂ)⁻¹ := by
    funext h
    simp [rootWeight, torusPart]
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (entry_mem_equivGroupRing _ _ _)
    (inv_entry_mem_equivGroupRing _ _))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem isRationalRep_coindRep (hρ : IsRationalRep R₀ ρ) : IsRationalRep R₀ (coindRep hR ρ) := by
  intro m
  induction m using cochains_induction with
  | const w =>
    have e : (fun h => coindRep hR ρ h (constC w)) =
        fun h : EquivGroup G n ℓ => constC (ρ (torusProj h) w) := by
      funext h
      refine Subtype.ext (funext fun T => funext fun u => ?_)
      rw [coindRep_apply, pullForm_apply]
      by_cases hT : T = ∅ <;> simp [Forms.single, hT]
    rw [e]
    exact linearMap_comp_mem_regularMaps (constC (S := unipotentSpace (n := n) (ℓ := ℓ) hR))
      (comp_mem_regularMaps (fun h : EquivGroup G n ℓ => torusProj h)
        (fun _ ha => torusProj_mem_equivGroupRing ha) (hρ w))
  | add m m' hm hm' =>
    simp_rw [map_add]
    exact add_mem hm hm'
  | mul g m hm =>
    let B : (unipotentSpace (n := n) (ℓ := ℓ) hR).ring →ₗ[ℂ]
        (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W →ₗ[ℂ]
          (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W :=
      LinearMap.mk₂ ℂ (fun g m => mulC g m)
        (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => add_smul _ _ _))
        (fun c g m => Subtype.ext (funext fun T => funext fun z =>
          smul_assoc c (g.1 z) (m.1 T z)))
        (fun g => map_add (mulC g)) fun c g => map_smul (mulC g) c
    have hg : (fun h => (⟨fun u => g.1 (rightMove h u), section_mem_of_mem_prodRing
        (rightMove_mem_prodRing (R₀ := R₀) g.2) h⟩ :
          (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)) ∈
        regularMaps (equivGroupRing R₀ n ℓ) (unipotentSpace (n := n) (ℓ := ℓ) hR).ring :=
      codRestrict_mem_regularMaps
        (U := Subalgebra.toSubmodule (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)
        (curry_mem_regularMaps (rightMove_mem_prodRing g.2)) _
    convert bilinear_mem_regularMaps B hg hm using 1
    funext h
    refine Subtype.ext (funext fun T => funext fun u => ?_)
    show (∏ a ∈ T, (rootWeight G a (torusPart h) : ℂ)) •
        ρ (torusProj h) (g.1 (rightMove h u) • m.1 T (rightMove h u)) =
      g.1 (rightMove h u) • (∏ a ∈ T, (rootWeight G a (torusPart h) : ℂ)) •
        ρ (torusProj h) (m.1 T (rightMove h u))
    rw [map_smul, smul_comm]
  | ext a m hm =>
    have e : (fun h => coindRep hR ρ h (extC a m)) =
        fun h => (rootWeight G a (torusPart h) : ℂ) • extC a (coindRep hR ρ h m) := by
      funext h
      exact Subtype.ext (pullForm_ext _ _ _ a m.1)
    rw [e]
    exact smul_mem_regularMaps (rootWeight_mem_equivGroupRing a)
      (linearMap_comp_mem_regularMaps (extC a) hm)

theorem isParityRep_coindRep (h : IsParityRep R₀ ρ σ) :
    IsParityRep R₀ (coindRep hR ρ) (signC σ) where
  rational := isRationalRep_coindRep hR h.rational
  sign_sign m := Subtype.ext (funext fun T => funext fun u => by
    simp [Forms.totalSign, h.sign_sign, smul_smul, ← mul_pow])
  sign_rep g m := Subtype.ext (funext fun T => funext fun u => by
    rw [coe_signC, coindRep_apply, coindRep_apply, Forms.totalSign, pullForm_apply, pullForm_apply,
      coe_signC, Forms.totalSign, map_smul, map_smul, h.sign_rep, smul_comm])

end FurtherTheory.EquivariantSplitting
