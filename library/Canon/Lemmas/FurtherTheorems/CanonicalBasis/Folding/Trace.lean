import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.LeadingBasis
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Motion
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Rotation

/-!
# The traces of the rotation

The rotation permutes the products of crossings between two words of fibres up to shorter ones. So
its trace on the operators of a degree is the number of products that are fixed.

* `FurtherTheorems.CanonicalBasis.trace_rotateHoms`.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {n : ℕ}
  (e : Var ν ≃ Fin (n + 1))

omit [Fintype I] [LinearOrder I] in
/-- A permutation of the variables acts on the operators in an ordering of the variables. -/
theorem toFinEnd_permOperators (π : Perm (Var ν)) (f : Module.End ℝ (Pol ν)) :
    toFinEnd e (permOperators ν π f) =
      (renameEquiv ℝ (e.permCongr π)).toLinearEquiv.conj (toFinEnd e f) :=
  LinearMap.ext fun g => by
    change rename e (rename π (f (rename π.symm (rename e.symm g)))) =
      rename (e.permCongr π) (rename e (f (rename e.symm (rename (e.permCongr π).symm g))))
    simp only [rename_rename]
    congr 2
    · funext x
      simp
    · congr 2
      funext x
      exact (e.symm_apply_apply _).symm

/-- The roots in the leading term as a product over all pairs of variables. -/
theorem leadingRoots_eq_prod (w w' : Word ν) (u : Perm (Var ν)) :
    leadingRoots C e w w' u = ∏ x : Var ν, ∏ y : Var ν,
      if place w' y < place w' x ∧ ¬place w (u.symm y) < place w (u.symm x) then
        (X (e y) - X (e x)) ^ arrows C x.1 y.1 else 1 := by
  classical
  rw [leadingRoots, rootProduct, ← Finset.univ_inter (Young.leadingSet _ _ _ _),
    ← Finset.prod_ite_mem, Fintype.prod_prod_type]
  refine (Fintype.prod_equiv e _ _ fun x => Fintype.prod_equiv e _ _ fun y => ?_).symm
  rw [varColour_apply, varColour_apply]
  have h : (wordLayout e w * (e.permCongr u)⁻¹) (e y) <
      (wordLayout e w * (e.permCongr u)⁻¹) (e x) ↔ place w (u.symm y) < place w (u.symm x) := by
    have hs : ∀ x, (e.permCongr u)⁻¹ (e x) = e (u.symm x) := fun x =>
      congrArg (fun x => e (u.symm x)) (e.symm_apply_apply x)
    rw [Perm.mul_apply, Perm.mul_apply, hs, hs, wordLayout_lt_iff]
  by_cases hxy : x.1 < y.1
  · refine if_congr ?_ rfl rfl
    rw [Young.leadingSet, Finset.mem_sdiff, mem_entries, mem_entries]
    simp only [varColour_apply, hxy, true_and, wordLayout_lt_iff, h]
  · simp [arrows_eq_zero C hxy]

end QuantumGroup.PositivityRoute

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute

variable {I : Type} [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

omit [LinearOrder I] in
/-- Conjugation with the rotation keeps the colours. -/
theorem conj_rotateVar_fst {u : Perm (Var (foldWeight C ν))} (hu : ∀ x, (u x).1 = x.1)
    (x : Var (foldWeight C ν)) : ((rotateVar C ν * u * (rotateVar C ν)⁻¹) x).1 = x.1 := by
  obtain ⟨x, rfl⟩ := (rotateVar C ν).surjective x
  change rotation C (u ((rotateVar C ν).symm (rotateVar C ν x))).1 = rotation C x.1
  rw [symm_apply_apply, hu]

variable [Fintype I]

/-- The degree of a permutation does not change under the rotation. -/
theorem permDegree_conj_rotateVar (w w' : Word ν) {u : Perm (Var (foldWeight C ν))}
    (hu : ∀ x, (u x).1 = x.1) :
    permDegree (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w'))
        (rotateVar C ν * u * (rotateVar C ν)⁻¹) =
      permDegree (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w')) u := by
  rw [permDegree, permDegree]
  refine congrArg Neg.neg (Fintype.sum_equiv (rotateVar C ν) _ _ fun x =>
    Fintype.sum_equiv (rotateVar C ν) _ _ fun y => ?_).symm
  have hs : ∀ x, (rotateVar C ν * u * (rotateVar C ν)⁻¹) (rotateVar C ν x) = rotateVar C ν (u x) :=
    fun x => congrArg (fun x => rotateVar C ν (u x)) ((rotateVar C ν).symm_apply_apply x)
  rw [hs, hs, show (unfold C).pairing (rotateVar C ν x).1 (rotateVar C ν y).1 = _ from
    pairing_unfold_rotation C x.1 y.1]
  by_cases h : (unfold C).pairing x.1 y.1 = 0
  · simp [h]
  · exact if_congr (and_congr (place_rotateVar_lt_iff C w h).symm
      (place_rotateVar_lt_iff C w' (x := u y) (y := u x)
        (by rw [hu, hu]; exact ne_of_eq_of_ne ((unfold C).symm y.1 x.1) h)).symm) rfl rfl

variable {n : ℕ} (e : Var (foldWeight C ν) ≃ Fin (n + 1))

/-- The roots in the leading terms under the rotation. -/
theorem rename_leadingRoots (w w' : Word ν) {u : Perm (Var (foldWeight C ν))}
    (hu : ∀ x, (u x).1 = x.1) :
    rename (e.permCongr (rotateVar C ν))
        (leadingRoots (unfold C) e (foldWord C w) (foldWord C w') u) =
      leadingRoots (unfold C) e (foldWord C w) (foldWord C w')
        (rotateVar C ν * u * (rotateVar C ν)⁻¹) := by
  have hu' : ∀ x, (u.symm x).1 = x.1 := fun x => by
    conv_rhs => rw [← u.apply_symm_apply x, hu]
  have hs : ∀ x, (rotateVar C ν * u * (rotateVar C ν)⁻¹).symm (rotateVar C ν x) =
      rotateVar C ν (u.symm x) := fun x =>
    congrArg (fun x => rotateVar C ν (u.symm x)) ((rotateVar C ν).symm_apply_apply x)
  have he : ∀ x, e.permCongr (rotateVar C ν) (e x) = e (rotateVar C ν x) := fun x =>
    congrArg (fun x => e (rotateVar C ν x)) (e.symm_apply_apply x)
  rw [leadingRoots_eq_prod, leadingRoots_eq_prod, map_prod]
  refine Fintype.prod_equiv (rotateVar C ν) _ _ fun x => ?_
  rw [map_prod]
  refine Fintype.prod_equiv (rotateVar C ν) _ _ fun y => ?_
  rw [hs, hs, show arrows (unfold C) (rotateVar C ν x).1 (rotateVar C ν y).1 = _ from
    arrows_rotation C x.1 y.1, apply_ite (rename (R := ℝ) _), map_one, map_pow, map_sub, rename_X,
    rename_X, he, he]
  by_cases h0 : arrows (unfold C) x.1 y.1 = 0
  · simp [h0]
  · have h : (unfold C).pairing y.1 x.1 ≠ 0 :=
      ne_of_eq_of_ne ((unfold C).symm y.1 x.1) (pairing_ne_zero_of_arrows_ne_zero C h0)
    exact if_congr (and_congr (place_rotateVar_lt_iff C w' h).symm (not_congr
      (place_rotateVar_lt_iff C w (x := u.symm y) (y := u.symm x)
        (by rwa [hu', hu'])).symm)) rfl rfl

variable {e}

omit [LinearOrder I] [Fintype I] in
/-- The rotation keeps the order of the variables of a colour. -/
theorem isMotion_rotateVar [LinearOrder I] [Fintype I] (he : IsVarOrder e) :
    Young.IsMotion (varColour e) (e.permCongr (rotateVar C ν)) := by
  have hs : ∀ x, e.permCongr (rotateVar C ν) (e x) = e (rotateVar C ν x) := fun x =>
    congrArg (fun x => e (rotateVar C ν x)) (e.symm_apply_apply x)
  refine ⟨fun x y => ?_, fun x y hxy h => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hs, hs, varColour_apply, varColour_apply, varColour_apply, varColour_apply]
    exact (rotation C).injective.eq_iff
  · obtain ⟨⟨x, r⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨y, r'⟩, rfl⟩ := e.surjective y
    rw [varColour_apply, varColour_apply] at hxy
    obtain rfl : x = y := hxy
    rw [hs, hs]
    by_contra hn
    have h1 := (he _ _ h.le).resolve_left (lt_irrefl _)
    have h2 := (he _ _ (not_lt.1 hn)).resolve_left (lt_irrefl _)
    have hr : r = r' := Fin.ext (le_antisymm h1.2 h2.2)
    exact h.ne (by rw [hr])

variable (ν) in
/-- The rotation of the operators of a degree between two words of fibres. -/
def rotateHoms (w w' : Word ν) (N : ℤ) :
    gradedOperators (unfold C) _ (foldWord C w) (foldWord C w') N →ₗ[ℝ]
      gradedOperators (unfold C) _ (foldWord C w) (foldWord C w') N :=
  (rotate C ν).toLinearMap.restrict fun _ hf => rotate_mem_foldWord C hf

/-- The rotation of the products of crossings between two words of fibres. -/
def rotateIndex {w w' : Word ν} {N : ℤ}
    (z : monomialIndex (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w')) N) :
    monomialIndex (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w')) N :=
  ⟨(⟨rotateVar C ν * z.1.1 * (rotateVar C ν)⁻¹, conj_rotateVar_fst C z.1.1.2⟩,
    z.1.2 ∘ (rotateVar C ν).symm), by
      rw [permDegree_conj_rotateVar C w w' z.1.1.2]
      refine Eq.trans ?_ z.2
      congr 2
      exact (rotateVar C ν).symm.sum_comp fun x => ((z.1.2 x : ℕ) : ℤ)⟩

/-- The products of crossings between two words of fibres that do not change under the rotation. -/
abbrev FixedIndex (w w' : Word ν) (N : ℤ) : Type :=
  {z : monomialIndex (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w')) N //
    (∀ x, z.1.1.1 (rotateVar C ν x) = rotateVar C ν (z.1.1.1 x)) ∧
      ∀ x, z.1.2 (rotateVar C ν x) = z.1.2 x}

/-- The trace of the rotation counts the products of crossings that do not change. -/
theorem trace_rotateHoms (w w' : Word ν) (N : ℤ) :
    LinearMap.trace ℝ _ (rotateHoms C ν w w' N) = Nat.card (FixedIndex C w w' N) := by
  classical
  have hC := pairing_unfold_self C
  have := Fintype.ofFinite
    (monomialIndex (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w')) N)
  have hcard : (Nat.card (FixedIndex C w w' N) : ℝ) = ∑ z : monomialIndex (unfold C) Sigma.fst
      (place (foldWord C w)) (place (foldWord C w')) N,
        if (∀ x, z.1.1.1 (rotateVar C ν x) = rotateVar C ν (z.1.1.1 x)) ∧
          ∀ x, z.1.2 (rotateVar C ν x) = z.1.2 x then 1 else 0 := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases Nat.eq_zero_or_eq_succ_pred (Fintype.card (Var (foldWeight C ν))) with hN | hN
  · have : IsEmpty (Var (foldWeight C ν)) := Fintype.card_eq_zero_iff.1 hN
    have h1 : rotateHoms C ν w w' N = LinearMap.id := LinearMap.ext fun f => Subtype.ext (by
      change permOperators _ (rotateVar C ν) f.1 = f.1
      rw [Subsingleton.elim (rotateVar C ν) 1, map_one]
      rfl)
    obtain ⟨b, hb, hb'⟩ := exists_gradedBasis (unfold C) hC (foldWord C w) (foldWord C w') N
    rw [h1, LinearMap.trace_eq_matrix_trace ℝ
        ((Module.Basis.span hb).map (LinearEquiv.ofEq _ _ hb')), LinearMap.toMatrix_id,
      Matrix.trace_one, hcard, Finset.sum_congr rfl
        fun z _ => if_pos ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩]
    simp
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Var (foldWeight C ν)) = n + 1 := ⟨_, hN⟩
  obtain ⟨e, he⟩ := exists_isVarOrder hn
  obtain ⟨b, hb, hb'⟩ := exists_leadingBasis (unfold C) hC he (foldWord C w) (foldWord C w') N
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, hcard]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hfix : rotateIndex C z = z ↔ (∀ x, z.1.1.1 (rotateVar C ν x) = rotateVar C ν (z.1.1.1 x)) ∧
      ∀ x, z.1.2 (rotateVar C ν x) = z.1.2 x := by
    have h1 : rotateIndex C z = z ↔ rotateVar C ν * z.1.1.1 * (rotateVar C ν)⁻¹ = z.1.1.1 ∧
        z.1.2 ∘ (rotateVar C ν).symm = z.1.2 :=
      Subtype.ext_iff.trans (Prod.ext_iff.trans (and_congr Subtype.ext_iff Iff.rfl))
    rw [h1, mul_inv_eq_iff_eq_mul, Equiv.ext_iff, Equiv.comp_symm_eq, funext_iff]
    exact and_congr (forall_congr' fun x => eq_comm) (forall_congr' fun x => eq_comm)
  obtain ⟨r, hr, hr'⟩ : ∃ r : gradedOperators (unfold C) _ (foldWord C w) (foldWord C w') N,
      rotateHoms C ν w w' N (b z) = b (rotateIndex C z) + r ∧ (r : Module.End ℝ _) =
        rotate C ν (b z : Module.End ℝ _) - (b (rotateIndex C z) : Module.End ℝ _) :=
    ⟨⟨_, sub_mem (rotateHoms C ν w w' N (b z)).2 (b (rotateIndex C z)).2⟩,
      Subtype.ext (add_sub_cancel _ _).symm, rfl⟩
  have hdiff : b.repr r z = 0 := by
    have hm := isMotion_rotateVar C he
    have hmc := he.monotone_varColour
    have hu : Young.IsPreserving (varColour e) (e.permCongr z.1.1.1) := fun x => by
      obtain ⟨v, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, symm_apply_apply, varColour_apply, varColour_apply, z.1.1.2]
    have hconj : e.permCongr (rotateIndex C z).1.1.1 = e.permCongr (rotateVar C ν) *
        e.permCongr z.1.1.1 * (e.permCongr (rotateVar C ν))⁻¹ := by
      change e.permCongrHom (rotateVar C ν * z.1.1.1 * (rotateVar C ν)⁻¹) = e.permCongrHom _ *
        e.permCongrHom _ * (e.permCongrHom _)⁻¹
      rw [map_mul, map_mul, map_inv]
    have hmono : rename (e.permCongr (rotateVar C ν)) (rename e (indexMonomial (unfold C) z)) =
        rename e (indexMonomial (unfold C) (rotateIndex C z)) := by
      have h : rename (rotateVar C ν) (indexMonomial (unfold C) z) =
          indexMonomial (unfold C) (rotateIndex C z) := by
        rw [indexMonomial, rename_monomial]
        exact congrArg (monomial · 1) (Finsupp.ext fun x => Finsupp.mapDomain_equiv_apply _ _)
      rw [← h, rename_rename, rename_rename]
      congr 2
      exact funext fun x => congrArg (fun x => e (rotateVar C ν x)) (e.symm_apply_apply x)
    have h1 := hm.conj_mem_below hmc (hb z)
    have h2 := hb (rotateIndex C z)
    rw [map_sub, Young.conj_smul, hm.conj_divDiffOfPerm hmc hu, map_mul, hmono,
      rename_leadingRoots C e w w' z.1.1.2, ← toFinEnd_permOperators, ← hconj] at h1
    rw [hconj, (hm.rename_divDiffOfPerm (R := ℝ) hmc hu).1, ← hconj] at h2
    refine hb' _ _ ?_ z le_rfl
    rw [hr', map_sub]
    exact (congrArg (· ∈ _) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem h1 h2)
  rw [hr, map_add, Finsupp.add_apply, hdiff, b.repr_self, Finsupp.single_apply, add_zero]
  exact if_congr hfix rfl rfl

end FurtherTheorems.CanonicalBasis
