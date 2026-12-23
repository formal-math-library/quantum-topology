import Canon.Lemmas.LanglandsStatement.Hecke.LatticeCoordinates
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Changes of parameters from extensions of scalars

When the quotient of `S'` by the ideal is the extension of scalars of that of `S` along the
parameters, and a module over `S'` is the extension of scalars along `S → S'` of a finite
projective one, the pair is a change of parameters.

## Main result

* `BeilinsonDrinfeldGrassmannian.IsQuotientChange.of_bijective`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace BeilinsonDrinfeldGrassmannian

variable {R S B S' : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]
  [CommRing S'] [Algebra R S'] [Algebra B S'] [Algebra S S']
  [IsScalarTower R S S']
  {E E' : Type u} [AddCommGroup E] [Module S E] [Module R E] [IsScalarTower R S E]
  [AddCommGroup E'] [Module S' E'] [Module B E'] [IsScalarTower B S' E'] [Module R E']
  [IsScalarTower R B E'] [Module S E'] [IsScalarTower S S' E'] [IsScalarTower R S E']
  {J : Ideal S} {J' : Ideal S'}

omit [Algebra R S'] [IsScalarTower R S S'] [IsScalarTower S S' E'] in
/-- The coordinates modulo the ideal commute with extension of scalars. -/
theorem map_lTensor_eq (φE : E →ₗ[S] E') (ci : E' →ₗ[S'] S') (i : E →ₗ[S] S)
    (hci : ∀ v, ci (φE v) = algebraMap S S' (i v)) (θ : B ⊗[R] (S ⧸ J) →+ S' ⧸ J')
    (hθe : ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk J' (algebraMap B S' b * algebraMap S S' s)) (y : B ⊗[R] E) :
    θ (((Submodule.mkQ J).restrictScalars R ∘ₗ i.restrictScalars R).lTensor B y) =
      Ideal.Quotient.mk J' (ci ((φE.restrictScalars R).liftBaseChange B y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b v =>
    refine (hθe b (i v)).trans (congrArg _ ?_)
    rw [LinearMap.liftBaseChange_tmul, ← algebraMap_smul S' b, LinearMap.map_smul,
      LinearMap.restrictScalars_apply, hci, smul_eq_mul]

/-- **Extensions of scalars are changes of parameters.** -/
theorem IsQuotientChange.of_bijective [Module.Projective S E] [Module.Finite S E]
    (φE : E →ₗ[S] E') (hbc : Function.Bijective (φE.liftBaseChange S'))
    (hJ : J.map (algebraMap S S') = J') (θ : B ⊗[R] (S ⧸ J) →+ S' ⧸ J')
    (hθ : Function.Bijective θ) (hθe : ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk J' (algebraMap B S' b * algebraMap S S' s)) :
    IsQuotientChange (B := B) J J' (IsScalarTower.toAlgHom R S S') (φE.restrictScalars R) where
  map_smul s v := (φE.map_smul s v).trans (algebraMap_smul S' s (φE v)).symm
  map_ideal := hJ
  mem_span_range s' := by
    obtain ⟨z, hz⟩ := hθ.2 (Ideal.Quotient.mk J' s')
    suffices ∀ z, ∃ w ∈ Submodule.span B (Set.range (IsScalarTower.toAlgHom R S S')),
        θ z = Ideal.Quotient.mk J' w by
      obtain ⟨w, hw, hwz⟩ := this z
      refine Submodule.mem_sup.2 ⟨w, hw, s' - w, ?_, add_sub_cancel _ _⟩
      exact Ideal.Quotient.eq.1 (hz.symm.trans hwz)
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add a b ha hb =>
      obtain ⟨u, hu, hau⟩ := ha
      obtain ⟨v, hv, hbv⟩ := hb
      exact ⟨u + v, add_mem hu hv, by rw [map_add, hau, hbv, map_add]⟩
    | tmul b c =>
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨b • algebraMap S S' s, Submodule.smul_mem _ b (Submodule.subset_span ⟨s, rfl⟩),
        (hθe b s).trans (congrArg _ (Algebra.smul_def b _).symm)⟩
  span_range := by
    refine eq_top_iff.2 fun w _ => ?_
    suffices ∀ z, φE.liftBaseChange S' z ∈
        Submodule.span S' (Set.range (φE.restrictScalars R)) by
      obtain ⟨z, rfl⟩ := hbc.2 w
      exact this z
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a v =>
      rw [LinearMap.liftBaseChange_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨v, rfl⟩)
  tensor x hx := by
    classical
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' S E
    obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
    let e := LinearEquiv.ofBijective _ hbc
    -- the coordinates
    let col : Fin n → E →ₗ[R] S ⧸ J := fun l =>
      ((Submodule.mkQ J).restrictScalars R) ∘ₗ (LinearMap.proj l ∘ₗ i).restrictScalars R
    let ci : Fin n → E' →ₗ[S'] S' := fun l =>
      (Algebra.linearMap S S' ∘ₗ LinearMap.proj l ∘ₗ i).liftBaseChange S' ∘ₗ e.symm.toLinearMap
    have hci : ∀ l v, ci l (φE v) = algebraMap S S' (i v l) := fun l v => by
      have hv : e.symm (φE v) = (1 : S') ⊗ₜ[S] v := e.symm_apply_eq.2 <| by
        show φE v = φE.liftBaseChange S' (1 ⊗ₜ[S] v)
        rw [LinearMap.liftBaseChange_tmul, one_smul]
      show (LinearMap.liftBaseChange S' _) (e.symm (φE v)) = _
      rw [hv, LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    have hcol : ∀ l, (col l).lTensor B x = 0 := fun l => by
      have h := map_lTensor_eq (R := R) φE (ci l) (LinearMap.proj l ∘ₗ i) (hci l) θ hθe x
      have hmem : ci l ((φE.restrictScalars R).liftBaseChange B x) ∈ J' := by
        have hmap := Submodule.mem_map_of_mem (f := ci l) hx
        rw [Submodule.map_smul''] at hmap
        exact Ideal.mul_le_left hmap
      refine hθ.1 (h.trans ?_)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
    let back : Fin n → (S ⧸ J) →ₗ[R] E ⧸ (J • (⊤ : Submodule S E)) := fun l =>
      ((Submodule.liftQ J ((J • (⊤ : Submodule S E)).mkQ ∘ₗ
        LinearMap.toSpanSingleton S E (p (Pi.single l 1))) fun s hs =>
          (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.smul_mem_smul hs trivial))).restrictScalars R
    have hsum : (J • (⊤ : Submodule S E)).mkQ.restrictScalars R = ∑ l, back l ∘ₗ col l := by
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ l, i v l • p (Pi.single l 1) := by
        refine (LinearMap.congr_fun hi v).symm.trans ?_
        show p (i v) = _
        conv_lhs => rw [pi_eq_sum_univ' (i v), map_sum]
        exact Finset.sum_congr rfl fun l _ => _root_.map_smul p _ _
      rw [LinearMap.sum_apply]
      refine (congrArg ((J • (⊤ : Submodule S E)).mkQ.restrictScalars R) hv).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
      rfl
    rw [hsum]
    show LinearMap.lTensorHom B (∑ l, back l ∘ₗ col l) x = 0
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    show (back l ∘ₗ col l).lTensor B x = 0
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hcol, map_zero]

end BeilinsonDrinfeldGrassmannian
