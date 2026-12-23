/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineBott
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Index

/-!
# Linearity of the index of coherent states

The index of coherent states of a compact group `K` commutes with the product with classes that are
restricted from `K`, and the index of a restricted class is its product with the representations.

## Main results

* `KTheory.CoherentStates.index_k0Product`: linearity over the classes for `K`.
* `KTheory.CoherentStates.index_restrictGroup`: the index of a restricted class is its product with
  the representations.
-/

open Filter Matrix Topology
open scoped Matrix.Norms.Operator

namespace KTheory.CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (S : CoherentStates K) (N : ℕ)
  {R R' B : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormedRing R']
  [NormedAlgebra ℂ R'] [CompleteSpace R'] [Ring B] [Algebra ℂ B] {σ : K →* (R →ₐ[ℂ] R)}
  {σ' : K →* (R' →ₐ[ℂ] R')} {σB : K →* (B →ₐ[ℂ] B)} (hσ : Continuous fun q : K × R => σ q.1 q.2)
  (hσ' : Continuous fun q : K × R' => σ' q.1 q.2) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {ρ : K →* Matrix ι ι ℂ} (hρ : Continuous ρ)
  {π : K →* Matrix κ κ ℂ} (hπ : Continuous π)

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [CompleteSpace R] [CompleteSpace R'] in
/-- The transforms of a tensor product with a fixed matrix. -/
theorem twistAction_tensorMatrix {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R}
    (h : IsCommutingPair σ' σB σ f g) (e : Matrix ι ι R') {d : Matrix κ κ B}
    (hdq : Intertwines σB π π d) (x : K) :
    twistAction σ (tensorRep ρ π) x (tensorMatrix f g e d) =
      tensorMatrix f g (twistAction σ' ρ x e) d := by
  have h₁ : (tensorMatrix f g e d).map (σ x) = tensorMatrix f g (e.map (σ' x)) (d.map (σB x)) := by
    ext p q
    simp [h.equivariant_left, h.equivariant_right]
  have h₂ : (π x).map (algebraMap ℂ B) * d.map (σB x) * (π x⁻¹).map (algebraMap ℂ B) = d := by
    rw [hdq x, Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  rw [twistAction_apply, twistAction_apply, h₁, tensorRep_apply, tensorRep_apply,
    ← tensorMatrix_map_algebraMap (f := f) (g := g),
    ← tensorMatrix_map_algebraMap (f := f) (g := g),
    tensorMatrix_mul h.commute, tensorMatrix_mul h.commute, h₂]

/-- The quantisation of a tensor product with a fixed matrix. -/
theorem quantMatrix_tensorMatrix {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (hf : Continuous f)
    (h : IsCommutingPair σ' σB σ f g) (e : Matrix ι ι R') {d : Matrix κ κ B}
    (hdq : Intertwines σB π π d) :
    S.quantMatrix N hσ (continuous_tensorRep hρ hπ) (tensorMatrix f g e d) =
      (tensorMatrix f g (S.quantMatrix N hσ' hρ e) d).submatrix
        (Equiv.prodAssoc (Fin (S.dim N)) ι κ).symm (Equiv.prodAssoc (Fin (S.dim N)) ι κ).symm := by
  ext ⟨k, i, u⟩ ⟨l, j, v⟩
  rw [quantMatrix_apply, submatrix_apply, tensorMatrix_apply]
  simp only [Equiv.prodAssoc_symm_apply, twistAction_tensorMatrix h e hdq, tensorMatrix_apply]
  rw [quantMatrix_apply]
  let τ : R' →L[ℂ] R := ((ContinuousLinearMap.mul ℂ R).flip (g (d u v))).comp ⟨f.toLinearMap, hf⟩
  refine Eq.trans ?_ (ContinuousLinearMap.integral_comp_comm τ
    (DualFrame.integrable_of_continuous ((((S.dualFrame N).vec k).continuous.mul
      ((S.dualFrame N).form l).continuous).smul (continuous_twistAction_entry hσ' hρ e i j))))
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
  exact (map_smul τ _ _).symm

/-- In large degree the class of a tensor product with a fixed idempotent is the product of the
classes. -/
theorem eventually_quantizedClass_tensorMatrix {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R}
    (hf : Continuous f) (h : IsCommutingPair σ' σB σ f g) {e : Matrix ι ι R'}
    (he : IsIdempotentElem e) (heq : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ' ρ t e = e)
    {d : Matrix κ κ B} (hd : IsIdempotentElem d) (hdq : Intertwines σB π π d) :
    ∀ᶠ N in atTop,
      S.quantizedClass N hσ (continuous_tensorRep hρ hπ) (tensorMatrix f g e d) =
        k0Product h (S.quantizedClass N hσ' hρ e) (idemClass σB π hπ d hd hdq) := by
  filter_upwards [S.eventually_isAlmostIdempotent hσ' hρ he heq] with N hq
  set J := Fin (S.dim N)
  set a : J × (ι × κ) ≃ (J × ι) × κ := (Equiv.prodAssoc _ _ _).symm
  have : CompleteSpace (Matrix (J × ι) (J × ι) R') := completeSpace_matrix
  have : CompleteSpace (Matrix (J × (ι × κ)) (J × (ι × κ)) R) := completeSpace_matrix
  set Φ : Matrix (J × ι) (J × ι) R' →ₐ[ℂ] Matrix (J × (ι × κ)) (J × (ι × κ)) R :=
    (Matrix.reindexAlgEquiv ℂ R a.symm).toAlgHom.comp (tensorLeft f g h.commute)
  have hΦ : Continuous Φ := (continuous_tensorLeft hf g h.commute).matrix_submatrix a a
  set Y : Matrix (J × (ι × κ)) (J × (ι × κ)) R :=
    (tensorMatrix f g (1 : Matrix (J × ι) (J × ι) R') d).submatrix a a
  have hmul : ∀ x : Matrix (J × ι) (J × ι) R',
      Φ x * Y = (tensorMatrix f g x d).submatrix a a ∧ Commute (Φ x) Y := fun x => by
    have hx : Φ x = (tensorMatrix f g x (1 : Matrix κ κ B)).submatrix a a := rfl
    rw [Commute, SemiconjBy, hx, submatrix_mul_equiv, submatrix_mul_equiv,
      tensorMatrix_mul h.commute, tensorMatrix_mul h.commute]
    simp
  have hY : IsIdempotentElem Y := by
    change Y * Y = Y
    rw [submatrix_mul_equiv, tensorMatrix_mul h.commute, Matrix.one_mul, hd.eq]
  have hquant : S.quantMatrix N hσ (continuous_tensorRep hρ hπ) (tensorMatrix f g e d) =
      Φ (S.quantMatrix N hσ' hρ e) * Y := by
    rw [(hmul _).1, S.quantMatrix_tensorMatrix N hσ hσ' hρ hπ hf h e hdq]
  obtain ⟨hprod, hspec⟩ := spectralIdempotent_mul (hq.map Φ hΦ) hY (hmul _).2
  have hq2 : IsAlmostIdempotent
      (S.quantMatrix N hσ (continuous_tensorRep hρ hπ) (tensorMatrix f g e d)) := by
    rw [hquant]; exact hprod
  have hsp : spectralIdempotent
      (S.quantMatrix N hσ (continuous_tensorRep hρ hπ) (tensorMatrix f g e d)) =
      (tensorMatrix f g (spectralIdempotent (S.quantMatrix N hσ' hρ e)) d).submatrix a a := by
    rw [hquant, hspec, ← map_spectralIdempotent hq Φ hΦ, (hmul _).1]
  unfold quantizedClass
  rw [dif_pos hq, dif_pos hq2, k0Product_idemClass h _ _ _ hπ hd hdq]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  have hrep : ∀ x, tensorRep (S.rep N) (tensorRep ρ π) x =
      (tensorRep (tensorRep (S.rep N) ρ) π x).submatrix a a := by
    intro x
    ext ⟨k, i, u⟩ ⟨l, j, v⟩
    simp [a, mul_assoc]
  rw [hsp, funext hrep]
  exact idemEquiv_submatrix a (isIdempotentElem_tensorMatrix h hq.isIdempotentElem hd)
    ((S.intertwines_spectralIdempotent_quantMatrix N hσ' hρ hq).tensor h hdq)

/-- The class of the quantisation of an idempotent fixed by `K` is its product with the
representation. -/
theorem quantizedClass_of_fixed {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) : S.quantizedClass N hσ hρ e =
      k0Product (isCommutingPair_scalars σ) (S.repClass N) (idemClass σ ρ hρ e he heq) := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  have : CompleteSpace (Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) := completeSpace_matrix
  have hq : S.quantMatrix N hσ hρ e =
      tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) (1 : Matrix (Fin (S.dim N)) _ ℂ) e := by
    rw [quantMatrix_eq, S.quantize_of_fixed N _ fun g => (twistAlgHom_eq_self_iff g).2 (heq g)]
    ext ⟨k, i⟩ ⟨l, j⟩
    rcases eq_or_ne k l with rfl | h
    · simp
    · simp [h]
  have hi : IsIdempotentElem (S.quantMatrix N hσ hρ e) := by
    rw [hq]
    exact isIdempotentElem_tensorMatrix (isCommutingPair_scalars σ) IsIdempotentElem.one he
  rw [quantizedClass, dif_pos (IsAlmostIdempotent.of_isIdempotentElem hi), repClass,
    k0Product_idemClass]
  exact idemClass_of_eq _ _ _ _ _ ((spectralIdempotent_of_isIdempotentElem hi).trans hq)

section Index

variable {H : Type*} [Group H] [TopologicalSpace H] {φ : H →* K}
  (hL : ∀ g, ‖S.overlap g‖ = 1 → g ∈ Set.range φ) (hsum : HasRestrictedSummands φ)

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [CompleteSpace R] [CompleteSpace R'] [TopologicalSpace H] in
/-- A commuting pair for `K` is one for `H`. -/
theorem isCommutingPair_comp {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (h : IsCommutingPair σ' σB σ f g) :
    IsCommutingPair (σ'.comp φ) (σB.comp φ) (σ.comp φ) f g :=
  ⟨h.commute, fun x => h.equivariant_left (φ x), fun x => h.equivariant_right (φ x)⟩

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [TopologicalSpace H] in
/-- The identity is equivariant along the change of group. -/
theorem id_comp_apply (x : H) (r : B) :
    AlgHom.id ℂ B (σB (φ x) r) = σB.comp φ x (AlgHom.id ℂ B r) := rfl

/-- The restriction of equivariant classes along a homomorphism of groups. -/
noncomputable def restrictGroup (σB : K →* (B →ₐ[ℂ] B)) (hφ : Continuous φ) :
    equivariantK0 σB →+ equivariantK0 (σB.comp φ) :=
  restrictMap (f := AlgHom.id ℂ B) id_comp_apply hφ

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The restriction of the class of an idempotent. -/
theorem restrictGroup_idemClass (hφ : Continuous φ) {d : Matrix κ κ B} (hd : IsIdempotentElem d)
    (hdq : Intertwines σB π π d) (hdq' : Intertwines (σB.comp φ) (π.comp φ) (π.comp φ) d) :
    restrictGroup σB hφ (idemClass σB π hπ d hd hdq) =
      idemClass (σB.comp φ) (π.comp φ) (hπ.comp hφ) d hd hdq' :=
  (restrictMap_idemClass id_comp_apply hφ hπ hd hdq).trans
    (idemClass_of_eq _ _ _ _ _ (Matrix.ext fun _ _ => rfl))

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [TopologicalSpace H] in
/-- The restriction of a tensor product of representations. -/
theorem tensorRep_comp : (tensorRep ρ π).comp φ = tensorRep (ρ.comp φ) (π.comp φ) := rfl

/-- The index of the product of an idempotent with a restricted idempotent. -/
theorem index_k0Product_idemClass (hφ : Continuous φ) {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R}
    (hf : Continuous f) (h : IsCommutingPair σ' σB σ f g) {e : Matrix ι ι R'}
    (he : IsIdempotentElem e) (heq : Intertwines (σ'.comp φ) (ρ.comp φ) (ρ.comp φ) e)
    {d : Matrix κ κ B} (hd : IsIdempotentElem d) (hdq : Intertwines σB π π d) :
    S.index hσ hL hsum (k0Product (isCommutingPair_comp (φ := φ) h)
        (idemClass (σ'.comp φ) (ρ.comp φ) (hρ.comp hφ) e he heq)
        (restrictGroup σB hφ (idemClass σB π hπ d hd hdq))) =
      ((fun N => k0Product h (S.quantizedClass N hσ' hρ e) (idemClass σB π hπ d hd hdq) :
        ℕ → equivariantK0 σ) : Filter.Germ atTop (equivariantK0 σ)) := by
  have hE : IsIdempotentElem (tensorMatrix f g e d) := isIdempotentElem_tensorMatrix h he hd
  have hdq' : Intertwines (σB.comp φ) (π.comp φ) (π.comp φ) d := fun x => hdq (φ x)
  have hEq : Intertwines (σ.comp φ) ((tensorRep ρ π).comp φ) ((tensorRep ρ π).comp φ)
      (tensorMatrix f g e d) := by
    rw [tensorRep_comp]
    exact Intertwines.tensor (isCommutingPair_comp (φ := φ) h) (ρ := ρ.comp φ) (π := ρ.comp φ)
      (ρ' := π.comp φ) (π' := π.comp φ) heq hdq'
  have h₁ : k0Product (isCommutingPair_comp (φ := φ) h)
      (idemClass (σ'.comp φ) (ρ.comp φ) (hρ.comp hφ) e he heq)
      (idemClass (σB.comp φ) (π.comp φ) (hπ.comp hφ) d hd hdq') =
        idemClass (σ.comp φ) ((tensorRep ρ π).comp φ) ((continuous_tensorRep hρ hπ).comp hφ)
          (tensorMatrix f g e d) hE hEq := by
    rw [k0Product_idemClass]
    rfl
  rw [restrictGroup_idemClass hπ hφ hd hdq hdq', h₁,
    S.index_idemClass hσ (continuous_tensorRep hρ hπ) hL hsum hφ hE hEq]
  exact Filter.Germ.coe_eq.2 (S.eventually_quantizedClass_tensorMatrix hσ hσ' hρ hπ hf h he
    (S.invariant_of_intertwines hL heq) hd hdq)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace R] in
/-- The class of an idempotent for `H` is that of one over a restricted representation. -/
theorem exists_of_eq_idemClass (hsum : HasRestrictedSummands φ) (hφ : Continuous φ)
    (P : EquivariantIdempotent (σ.comp φ)) :
    ∃ (m : ℕ) (ρ : K →* Matrix (Fin m) (Fin m) ℂ) (hρ : Continuous ρ) (e : Matrix (Fin m) (Fin m) R)
      (he : IsIdempotentElem e) (heq : Intertwines (σ.comp φ) (ρ.comp φ) (ρ.comp φ) e),
      equivariantK0.of P = idemClass (σ.comp φ) (ρ.comp φ) (hρ.comp hφ) e he heq := by
  obtain ⟨m, ρ, hρ, e, he, heq, hP⟩ := exists_restricted hsum P
  refine ⟨m, ρ, hρ, e, he, heq, ?_⟩
  rw [← idemClass_matrix P]
  exact idemClass_congr _ _ _ _ _ _ hP

/-- **The index is linear** over the classes restricted from `K`. -/
theorem index_k0Product (hφ : Continuous φ) {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (hf : Continuous f)
    (h : IsCommutingPair σ' σB σ f g) (x : equivariantK0 (σ'.comp φ)) (y : equivariantK0 σB) :
    S.index hσ hL hsum (k0Product (isCommutingPair_comp (φ := φ) h) x (restrictGroup σB hφ y)) =
      (S.index hσ' hL hsum x).map fun z => k0Product h z y := by
  let mapHom : Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ') →+
      Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
    { toFun := fun z => z.map fun z => k0Product h z y
      map_zero' := Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => by simp)
      map_add' := fun a b => Filter.Germ.inductionOn₂ a b fun u v =>
        Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => by simp) }
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (S.index hσ hL hsum).comp ((k0Product (isCommutingPair_comp (φ := φ) h)).flip
      (restrictGroup σB hφ y))) (ψ := mapHom.comp (S.index hσ' hL hsum)) fun P => ?_) x
  obtain ⟨m, ρ, hρ, e, he, heq, hP⟩ := exists_of_eq_idemClass hsum hφ P
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hP, AddMonoidHom.flip_apply,
    S.index_idemClass hσ' hρ hL hsum hφ he heq]
  let classHom : equivariantK0 σB →+ Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
    { toFun := fun y => ((fun N => k0Product h (S.quantizedClass N hσ' hρ e) y :
        ℕ → equivariantK0 σ) : Filter.Germ atTop (equivariantK0 σ))
      map_zero' := Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => by simp)
      map_add' := fun a b => Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => by simp) }
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (S.index hσ hL hsum).comp ((k0Product (isCommutingPair_comp (φ := φ) h)
      (idemClass (σ'.comp φ) (ρ.comp φ) (hρ.comp hφ) e he heq)).comp (restrictGroup σB hφ)))
    (ψ := classHom) fun Q => ?_) y
  rw [← idemClass_matrix Q]
  exact S.index_k0Product_idemClass hσ hσ' hρ Q.continuous_rep hL hsum hφ hf h he heq
    Q.isIdempotentElem Q.equivariant

/-- **The index of a restricted class** is its product with the representations. -/
theorem index_restrictGroup (hφ : Continuous φ) (y : equivariantK0 σ) :
    S.index hσ hL hsum (restrictGroup σ hφ y) =
      ((fun N => k0Product (isCommutingPair_scalars σ) (S.repClass N) y : ℕ → equivariantK0 σ) :
        Filter.Germ atTop (equivariantK0 σ)) := by
  let classHom : equivariantK0 σ →+ Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
    { toFun := fun y => ((fun N => k0Product (isCommutingPair_scalars σ) (S.repClass N) y :
        ℕ → equivariantK0 σ) : Filter.Germ atTop (equivariantK0 σ))
      map_zero' := Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => by simp)
      map_add' := fun a b => Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => by simp) }
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (S.index hσ hL hsum).comp (restrictGroup σ hφ)) (ψ := classHom) fun Q => ?_) y
  have hQ : Intertwines (σ.comp φ) (Q.rep.comp φ) (Q.rep.comp φ) Q.matrix :=
    fun x => Q.equivariant (φ x)
  rw [← idemClass_matrix Q, AddMonoidHom.comp_apply,
    restrictGroup_idemClass Q.continuous_rep hφ Q.isIdempotentElem Q.equivariant hQ,
    S.index_idemClass hσ Q.continuous_rep hL hsum hφ Q.isIdempotentElem hQ]
  exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun N =>
    S.quantizedClass_of_fixed N hσ Q.continuous_rep Q.isIdempotentElem Q.equivariant)

end Index

end KTheory.CoherentStates
