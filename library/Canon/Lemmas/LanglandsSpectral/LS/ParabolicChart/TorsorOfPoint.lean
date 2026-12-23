import Canon.Lemmas.AffineGroup.Torsor.Effective
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Point

/-!
# The reduction of an orbit point

An orbit point of a torsor cuts out a closed subscheme that is a torsor of the subgroup, and maps
of torsors that respect orbit points restrict to these.

## Main results

* `LanglandsSpectral.OrbitChart.IsPoint.exists_reduction`: the reduction of an orbit point.
* `LanglandsSpectral.OrbitChart.existsUnique_map_reduction`: its functoriality.
-/

noncomputable section

universe u

open TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π) {B : Type u} [CommRing B]
  [Algebra k B] {T : AffineTorsor k H B}

/-- The equations of the reduction of an orbit point. -/
def pointIdeal (ψ : O.Q →ₐ[k] T.A) : Ideal T.A :=
  Ideal.span (Set.range fun x : O.Q ↦ ψ x - algebraMap k T.A (counit (R := k) (x : H)))

/-- The equations of the reduction hold on it. -/
theorem mk_pointIdeal (ψ : O.Q →ₐ[k] T.A) (x : O.Q) :
    Ideal.Quotient.mk (O.pointIdeal ψ) (ψ x) =
      algebraMap k (T.A ⧸ O.pointIdeal ψ) (counit (R := k) (x : H)) := by
  rw [IsScalarTower.algebraMap_apply k T.A (T.A ⧸ O.pointIdeal ψ), Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, rfl⟩)

variable {ψ : O.Q →ₐ[k] T.A}

/-- The coaction on an orbit point, read after a map out of the torsor. -/
theorem lift_coact_apply (hψ : O.IsPoint T ψ) {C : Type u} [CommRing C] [Algebra k C]
    (f : T.A →ₐ[k] C) (g : H →ₐ[k] C) (x : O.Q) :
    Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) (T.coaction.coact (ψ x)) =
      Algebra.TensorProduct.lift (f.comp ψ) g (fun _ _ ↦ Commute.all _ _)
        (O.coaction.coact x) := by
  rw [← AlgHom.toLinearMap_apply ψ, ← hψ.isEquivariant.apply x]
  induction O.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y c => simp

/-- The coaction followed by the counit of the chart is the inclusion. -/
theorem lift_counit_coact {C : Type u} [CommRing C] [Algebra k C] (g : H →ₐ[k] C) (x : O.Q) :
    Algebra.TensorProduct.lift
      (((Algebra.ofId k C).comp (Bialgebra.counitAlgHom k H)).comp O.Q.val) g
        (fun _ _ ↦ Commute.all _ _) (O.coaction.coact x) = g (x : H) := by
  have h := congrArg (fun z ↦ g (TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z)))
    (O.comul_coe x)
  simp only [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h
  rw [h]
  induction O.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y c => simp [Algebra.smul_def, Algebra.ofId_apply]

/-- The translation to a reduction is constant on the functions of the chart. -/
theorem map_translation_eq (hψ : O.IsPoint T ψ) {C : Type u} [CommRing C] [Algebra k C]
    (f : T.A →ₐ[k] C) (g : WithConv (H →ₐ[k] C)) (x : O.Q)
    (hf : ∀ y : O.Q, f (ψ y) = algebraMap k C (counit (R := k) (y : H)))
    (hfg : T.isAlgebraCoaction.act f g (ψ x) = algebraMap k C (counit (R := k) (x : H))) :
    g.ofConv (x : H) = algebraMap k C (counit (R := k) (x : H)) := by
  rw [T.isAlgebraCoaction.act_apply, O.lift_coact_apply hψ] at hfg
  rw [← hfg, ← O.lift_counit_coact g.ofConv x]
  congr 2
  exact AlgHom.ext fun y ↦ (hf y).symm

/-- The translation from a point of a torsor to a point of a reduction, after the antipode, is the
orbit point at the first. -/
theorem translation_antipode_eq (hψ : O.IsPoint T ψ) {D : Type u} [CommRing D] [Algebra k D]
    (f : T.A →ₐ[k] D) (g : WithConv (H →ₐ[k] D))
    (hg : ∀ y : O.Q, T.isAlgebraCoaction.act f g (ψ y) =
      algebraMap k D (counit (R := k) (y : H))) (x : O.Q) :
    g.ofConv (HopfAlgebra.antipode k (x : H)) = f (ψ x) := by
  let S := HopfAlgebra.antipodeAlgHom k H
  -- evaluate the translation equation against the antipode
  let L : (O.Q ⊗[k] H) ⊗[k] H →ₗ[k] D := LinearMap.mul' k D ∘ₗ TensorProduct.map
    (Algebra.TensorProduct.lift (f.comp ψ) g.ofConv fun _ _ ↦ Commute.all _ _).toLinearMap
    (g.ofConv.comp S).toLinearMap
  have e₁ : L (O.coaction.coact.rTensor H (O.coaction.coact x)) = g.ofConv (S x) := by
    have hy : ∀ y : O.Q, Algebra.TensorProduct.lift (f.comp ψ) g.ofConv
        (fun _ _ ↦ Commute.all _ _) (O.coaction.coact y) =
        algebraMap k D (counit (R := k) (y : H)) := fun y ↦ by
      rw [← O.lift_coact_apply hψ, ← T.isAlgebraCoaction.act_apply, hg]
    rw [show g.ofConv (S x) = _ from (O.lift_counit_coact (g.ofConv.comp S) x).symm]
    induction O.coaction.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y c =>
      simp only [LinearMap.rTensor_tmul, L, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul]
      exact congrArg (· * _) (hy y)
  have e₂ : L (O.coaction.coact.rTensor H (O.coaction.coact x)) = f (ψ x) := by
    have hco : O.coaction.coact.rTensor H (O.coaction.coact x) =
        (TensorProduct.assoc k O.Q H H).symm
          ((comul (R := k) (A := H)).lTensor O.Q (O.coaction.coact x)) := by
      rw [← O.coaction.assoc_rTensor_coact, LinearEquiv.symm_apply_apply]
    rw [hco]
    conv_rhs => rw [← O.coaction.rid_lTensor_counit_coact x]
    induction O.coaction.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y c =>
      have hc : f (ψ (counit (R := k) c • y)) =
          f (ψ y) * g.ofConv (LinearMap.mul' k H
            ((HopfAlgebra.antipode k).lTensor H (comul c))) := by
        rw [HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes, map_smul, map_smul,
          Algebra.smul_def, mul_comm]
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rw [hc]
      induction comul (R := k) c using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, tmul_add, mul_add, hu, hv]
      | tmul d e => simp [L, S, mul_assoc]
  exact e₁.symm.trans e₂

variable (hπ : Function.Surjective π)

/-- The coaction of the subgroup on the reduction of an orbit point. -/
theorem IsPoint.exists_coaction (hψ : O.IsPoint T ψ) :
    ∃ P : RightComodule k H' (T.A ⧸ O.pointIdeal ψ), P.IsAlgebraCoaction ∧
      ∀ a, P.coact (Ideal.Quotient.mkₐ k (O.pointIdeal ψ) a) =
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (O.pointIdeal ψ)) (π : H →ₐ[k] H')
          (T.coaction.coact a) := by
  classical
  let I := O.pointIdeal ψ
  let A' := T.A ⧸ I
  let mk : T.A →ₐ[k] A' := Ideal.Quotient.mkₐ k I
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective k I
  have hmkψ : ∀ x : O.Q, mk (ψ x) = algebraMap k A' (counit (R := k) (x : H)) :=
    O.mk_pointIdeal ψ
  -- the coaction
  let F : T.A →ₐ[k] A' ⊗[k] H' :=
    (Algebra.TensorProduct.map mk (π : H →ₐ[k] H')).comp T.isAlgebraCoaction.algHom
  have hF : ∀ x : O.Q, F (ψ x) = algebraMap k _ (counit (R := k) (x : H)) := fun x ↦ by
    show Algebra.TensorProduct.map mk (π : H →ₐ[k] H') (T.coaction.coact (ψ x)) = _
    have key := O.lift_coact_apply hψ
      ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp mk)
      ((Algebra.TensorProduct.includeRight : H' →ₐ[k] A' ⊗[k] H').comp (π : H →ₐ[k] H')) x
    have hl : ∀ z : T.A ⊗[k] H, Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp mk)
        ((Algebra.TensorProduct.includeRight : H' →ₐ[k] A' ⊗[k] H').comp (π : H →ₐ[k] H'))
        (fun _ _ ↦ Commute.all _ _) z = Algebra.TensorProduct.map mk (π : H →ₐ[k] H') z :=
      fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a c => simp
    rw [← hl, key]
    have hsplit : (((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp mk).comp ψ) =
        ((Algebra.ofId k (A' ⊗[k] H')).comp (Bialgebra.counitAlgHom k H)).comp O.Q.val :=
      AlgHom.ext fun y ↦ by
        simp only [AlgHom.comp_apply, hmkψ]
        exact (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').commutes _
    rw [show Algebra.TensorProduct.lift
      (((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp mk).comp ψ) _ _
        (O.coaction.coact x) = _ from DFunLike.congr_fun
        (congrArg (fun f ↦ Algebra.TensorProduct.lift f
          ((Algebra.TensorProduct.includeRight : H' →ₐ[k] A' ⊗[k] H').comp (π : H →ₐ[k] H'))
            (fun _ _ ↦ Commute.all _ _)) hsplit) _, O.lift_counit_coact, AlgHom.comp_apply,
      show (π : H →ₐ[k] H') (x : H) = π (x : H) from rfl, O.map_eq_counit, AlgHom.commutes]
  let ρ : A' →ₐ[k] A' ⊗[k] H' := Ideal.Quotient.liftₐ I F fun a ha ↦
    (Ideal.span_le (I := RingHom.ker F)).2 (by
      rintro _ ⟨x, rfl⟩
      simp [hF]) ha
  have hρ : ∀ a, ρ (mk a) = Algebra.TensorProduct.map mk (π : H →ₐ[k] H') (T.coaction.coact a) :=
    fun _ ↦ rfl
  let P : RightComodule k H' A' := RightComodule.ofAlgHom ρ
    (LinearMap.ext fun y ↦ by
      obtain ⟨a, rfl⟩ := hmk y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hρ]
      have h₁ : ∀ z : T.A ⊗[k] H, TensorProduct.assoc k A' H' H' (ρ.toLinearMap.rTensor H'
          (Algebra.TensorProduct.map mk (π : H →ₐ[k] H') z)) =
          TensorProduct.map mk.toLinearMap
            (TensorProduct.map (π : H →ₐ[k] H').toLinearMap (π : H →ₐ[k] H').toLinearMap)
            (TensorProduct.assoc k T.A H H (T.coaction.coact.rTensor H z)) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul b c =>
          simp only [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
            AlgHom.toLinearMap_apply, hρ]
          induction T.coaction.coact b using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
          | tmul d e => simp
      rw [h₁, T.coaction.assoc_rTensor_coact]
      induction T.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply]
        refine congrArg _ ?_
        exact CoalgHomClass.map_comp_comul_apply π c)
    (LinearMap.ext fun y ↦ by
      obtain ⟨a, rfl⟩ := hmk y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, hρ]
      have h₂ : ∀ z : T.A ⊗[k] H, TensorProduct.rid k A' ((counit (R := k) (A := H')).lTensor A'
          (Algebra.TensorProduct.map mk (π : H →ₐ[k] H') z)) =
          mk (TensorProduct.rid k T.A ((counit (R := k) (A := H)).lTensor T.A z)) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul b c => simp [CoalgHomClass.counit_comp_apply]
      rw [h₂, T.coaction.rid_lTensor_counit_coact])
  have hP : P.IsAlgebraCoaction := RightComodule.isAlgebraCoaction_ofAlgHom _ _
  have hPmk : ∀ a, P.coact (mk a) =
      Algebra.TensorProduct.map mk (π : H →ₐ[k] H') (T.coaction.coact a) := hρ
  exact ⟨P, hP, hPmk⟩

/-- The reduction of an orbit point covers the base. -/
theorem IsPoint.faithfullyFlat (hψ : O.IsPoint T ψ) :
    Module.FaithfullyFlat B (T.A ⧸ O.pointIdeal ψ) := by
  classical
  let I := O.pointIdeal ψ
  let A' := T.A ⧸ I
  let mk : T.A →ₐ[k] A' := Ideal.Quotient.mkₐ k I
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective k I
  have hmkψ : ∀ x : O.Q, mk (ψ x) = algebraMap k A' (counit (R := k) (x : H)) :=
    O.mk_pointIdeal ψ
  have := T.isTorsor.faithfullyFlat
  -- faithful flatness: after base change to the torsor it is the fibre over the orbit point
  let S := HopfAlgebra.antipodeAlgHom k H
  let Q' : Subalgebra k H := O.Q.map S
  have hSS : ∀ y, S (S y) = y := antipode_antipode_of_commRing
  have hSQ : ∀ y : Q', S (y : H) ∈ O.Q := by
    rintro ⟨_, x, hx, rfl⟩
    exact (hSS x).symm ▸ hx
  let toQ : Q' →ₐ[k] O.Q := (S.comp Q'.val).codRestrict _ hSQ
  let ψ' : Q' →ₐ[k] T.A := ψ.comp toQ
  have hψ'S : ∀ x : O.Q, ψ' ⟨S x, Subalgebra.mem_map.2 ⟨x, x.2, rfl⟩⟩ = ψ x := fun x ↦
    congrArg ψ (Subtype.ext (hSS (x : H)))
  let _ : Algebra Q' T.A := ψ'.toAlgebra
  have hff : Module.FaithfullyFlat T.A (T.A ⊗[Q'] H) :=
    O.faithfullyFlat T.A ψ' (by
      refine Eq.trans ?_ hψ.span_eq_top
      exact congrArg (fun s ↦ Ideal.span (Set.range s)) (funext fun j ↦ hψ'S (O.q j)))
  let C := T.A ⊗[Q'] H
  let cl : T.A →ₐ[k] C := (Algebra.TensorProduct.includeLeft (S := T.A)).restrictScalars k
  let cr : H →ₐ[k] C :=
    (Algebra.TensorProduct.includeRight (R := Q') (A := T.A)).restrictScalars k
  let can : T.A →ₐ[k] C :=
    (Algebra.TensorProduct.lift cl cr fun _ _ ↦ Commute.all _ _).comp T.isAlgebraCoaction.algHom
  have hcl : ∀ y : O.Q, cl (ψ y) = cr (S y) := fun y ↦ by
    rw [← hψ'S y]
    show (ψ' ⟨S y, _⟩ ⊗ₜ[Q'] (1 : H) : C) = (1 : T.A) ⊗ₜ[Q'] S (y : H)
    rw [show ψ' ⟨S (y : H), _⟩ = algebraMap Q' T.A
      ⟨S y, Subalgebra.mem_map.2 ⟨y, y.2, rfl⟩⟩ from rfl, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
    exact congrArg _ (by simp [Algebra.smul_def])
  have hcan : ∀ x : O.Q, can (ψ x) = algebraMap k C (counit (R := k) (x : H)) := fun x ↦ by
    show Algebra.TensorProduct.lift cl cr (fun _ _ ↦ Commute.all _ _)
      (T.coaction.coact (ψ x)) = _
    rw [O.lift_coact_apply hψ]
    have h := congrArg (fun z ↦ cr (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H z)))
      (O.comul_coe x)
    simp only [HopfAlgebra.mul_antipode_rTensor_comul_apply] at h
    rw [AlgHom.commutes] at h
    rw [h]
    clear h
    induction O.coaction.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y c => simp [hcl, S]
  let can' : A' →ₐ[k] C := Ideal.Quotient.liftₐ I can fun a ha ↦
    (Ideal.span_le (I := RingHom.ker can)).2 (by
      rintro _ ⟨x, rfl⟩
      simp [hcan]) ha
  have hcan' : ∀ a, can' (mk a) = can a := fun _ ↦ rfl
  let cB : A' →ₐ[B] C :=
    { can'.toRingHom with
      commutes' := fun b ↦ by
        show can (algebraMap B T.A b) = algebraMap B C b
        show Algebra.TensorProduct.lift cl cr (fun _ _ ↦ Commute.all _ _)
          (T.coaction.coact (algebraMap B T.A b)) = _
        rw [RightComodule.mem_invariants.mp (T.isTorsor.isInvariantOver b),
          Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  let Φ : T.A ⊗[B] A' →ₐ[T.A] C :=
    Algebra.TensorProduct.lift (Algebra.ofId T.A C) cB fun _ _ ↦ Commute.all _ _
  have hΦ : ∀ a b, Φ (a ⊗ₜ mk b) = cl a * can b := fun a b ↦
    Algebra.TensorProduct.lift_tmul ..
  let x₁ : T.A →ₐ[k] T.A ⊗[B] A' :=
    (Algebra.TensorProduct.includeLeft (S := T.A)).restrictScalars k
  let y₁ : T.A →ₐ[k] T.A ⊗[B] A' :=
    ((Algebra.TensorProduct.includeRight (R := B) (A := T.A)).restrictScalars k).comp mk
  have hxy₁ : ∀ b, x₁ (algebraMap B T.A b) = y₁ (algebraMap B T.A b) := fun b ↦ by
    show (algebraMap B T.A b ⊗ₜ[B] (1 : A')) = (1 : T.A) ⊗ₜ[B] algebraMap B A' b
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  let g₁ := T.isTorsor.translation x₁ y₁ hxy₁
  have hg₁ : T.isAlgebraCoaction.act x₁ g₁ = y₁ := T.isTorsor.act_translation _ _ hxy₁
  have hg₁S : ∀ x : O.Q, g₁.ofConv (S x) = x₁ (ψ x) :=
    O.translation_antipode_eq hψ x₁ g₁ fun y ↦ by
      rw [hg₁]
      show (1 : T.A) ⊗ₜ[B] mk (ψ y) = _
      rw [hmkψ]
      exact ((Algebra.TensorProduct.includeRight (R := B) (A := T.A) :
        A' →ₐ[B] T.A ⊗[B] A').restrictScalars k).commutes _
  let gQ : H →ₐ[Q'] T.A ⊗[B] A' :=
    { g₁.ofConv.toRingHom with
      commutes' := fun y ↦ by
        show g₁.ofConv (y : H) = x₁ (ψ (toQ y))
        rw [← hg₁S]
        exact congrArg _ (hSS (y : H)).symm }
  let Ψ : C →ₐ[T.A] T.A ⊗[B] A' :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft gQ fun _ _ ↦ Commute.all _ _
  have hΨ : ∀ a h, Ψ (a ⊗ₜ h) = x₁ a * g₁.ofConv h := fun a h ↦
    Algebra.TensorProduct.lift_tmul ..
  let Φk := Φ.restrictScalars k
  have hΦx : Φk.comp x₁ = cl := AlgHom.ext fun a ↦ by
    show Φ (a ⊗ₜ (1 : A')) = _
    rw [show (1 : A') = mk 1 from (map_one mk).symm, hΦ, map_one, mul_one]
  have hΦy : Φk.comp y₁ = can := AlgHom.ext fun a ↦ by
    show Φ ((1 : T.A) ⊗ₜ mk a) = _
    rw [hΦ, map_one, one_mul]
  have hΦg : Φk.comp g₁.ofConv = cr := by
    refine congrArg WithConv.ofConv (a₁ := toConv (Φk.comp g₁.ofConv)) (a₂ := toConv cr) ?_
    refine (T.isTorsor.existsUnique_act_eq (Φk.comp x₁) (Φk.comp y₁) fun b ↦
      congrArg Φk (hxy₁ b)).unique ?_ ?_
    · rw [← T.isAlgebraCoaction.comp_act, hg₁]
    · rw [hΦx, hΦy]
      exact AlgHom.ext fun a ↦ T.isAlgebraCoaction.act_apply ..
  let eqv : T.A ⊗[B] A' ≃ₐ[T.A] C := AlgEquiv.ofAlgHom Φ Ψ
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun h ↦ by
      show Φ (Ψ ((1 : T.A) ⊗ₜ h)) = (1 : T.A) ⊗ₜ h
      rw [hΨ, map_one, one_mul]
      exact DFunLike.congr_fun hΦg h))
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun y ↦ by
      obtain ⟨a, rfl⟩ := hmk y
      show Ψ (Φ ((1 : T.A) ⊗ₜ mk a)) = (1 : T.A) ⊗ₜ mk a
      rw [hΦ, map_one, one_mul]
      refine Eq.trans ?_ (DFunLike.congr_fun hg₁ a)
      rw [T.isAlgebraCoaction.act_apply]
      show Ψ (Algebra.TensorProduct.lift cl cr (fun _ _ ↦ Commute.all _ _) (T.coaction.coact a)) = _
      induction T.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c => simp [cl, cr, hΨ]))
  have hffA : Module.FaithfullyFlat B A' := by
    have : Module.FaithfullyFlat T.A (T.A ⊗[B] A') :=
      Module.FaithfullyFlat.of_linearEquiv T.A C eqv.toLinearEquiv
    exact .of_faithfullyFlat_tensorProduct B T.A A'
  exact hffA

include hπ in
/-- **An orbit point gives a reduction.** -/
theorem IsPoint.exists_reduction (hψ : O.IsPoint T ψ) :
    ∃ (U : AffineTorsor k H' B) (r : HomAlong π (AlgHom.id k B) T U),
      Function.Surjective r.toAlgHom ∧ RingHom.ker r.toAlgHom = O.pointIdeal ψ := by
  classical
  let I := O.pointIdeal ψ
  let A' := T.A ⧸ I
  let mk : T.A →ₐ[k] A' := Ideal.Quotient.mkₐ k I
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective k I
  have hmkψ : ∀ x : O.Q, mk (ψ x) = algebraMap k A' (counit (R := k) (x : H)) :=
    O.mk_pointIdeal ψ
  obtain ⟨P, hP, hPmk⟩ := hψ.exists_coaction
  have hinv : P.IsInvariantOver B := fun b ↦ by
    show _ = _
    rw [show algebraMap B A' b = mk (algebraMap B T.A b) from rfl, hPmk,
      RightComodule.mem_invariants.mp (T.isTorsor.isInvariantOver b)]
    simp [mk]
    rfl
  have hffA : Module.FaithfullyFlat B A' := hψ.faithfullyFlat
  -- the shear
  let x₂ : A' →ₐ[k] A' ⊗[B] A' := (Algebra.TensorProduct.includeLeft (S := B)).restrictScalars k
  let y₂ : A' →ₐ[k] A' ⊗[B] A' :=
    (Algebra.TensorProduct.includeRight (R := B) (A := A')).restrictScalars k
  have hxy₂ : ∀ b, (x₂.comp mk) (algebraMap B T.A b) = (y₂.comp mk) (algebraMap B T.A b) :=
    fun b ↦ by
    show (algebraMap B A' b ⊗ₜ[B] (1 : A')) = (1 : A') ⊗ₜ[B] algebraMap B A' b
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let g₂ := T.isTorsor.translation (x₂.comp mk) (y₂.comp mk) hxy₂
  have hg₂ : T.isAlgebraCoaction.act (x₂.comp mk) g₂ = y₂.comp mk :=
    T.isTorsor.act_translation _ _ hxy₂
  have hconst : ∀ (f : A' →ₐ[k] A' ⊗[B] A') (y : O.Q), f (mk (ψ y)) =
      algebraMap k _ (counit (R := k) (y : H)) := fun f y ↦ by rw [hmkψ, AlgHom.commutes]
  have hker : RingHom.ker (π : H →ₐ[k] H') ≤ RingHom.ker g₂.ofConv := by
    rw [O.ker_eq, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.commutes]
    exact O.map_translation_eq hψ (x₂.comp mk) g₂ x (hconst x₂)
      ((DFunLike.congr_fun hg₂ (ψ x)).trans (hconst y₂ x))
  obtain ⟨gb, hgb⟩ : ∃ gb : H' →ₐ[k] A' ⊗[B] A', ∀ h, gb (π h) = g₂.ofConv h := by
    refine ⟨AlgHom.liftOfSurjective (π : H →ₐ[k] H') hπ g₂.ofConv hker, fun h ↦ ?_⟩
    exact AlgHom.liftOfSurjective_apply _ hπ g₂.ofConv hker h
  let Sh : A' ⊗[B] A' →ₐ[k] A' ⊗[k] H' := (hP.relShear hinv).restrictScalars k
  let Ψ₂ : A' ⊗[k] H' →ₐ[k] A' ⊗[B] A' :=
    Algebra.TensorProduct.lift x₂ gb fun _ _ ↦ Commute.all _ _
  have hShx : Sh.comp x₂ = Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun a ↦ by simp [Sh, x₂, relShear_tmul, hP.coact_one]
  have hShy : ∀ a, Sh (y₂ (mk a)) =
      Algebra.TensorProduct.map mk (π : H →ₐ[k] H') (T.coaction.coact a) := fun a ↦ by
    refine Eq.trans ?_ (hPmk a)
    simp [Sh, y₂, relShear_tmul, ← Algebra.TensorProduct.one_def, mk]
    rfl
  have hShg : Sh.comp g₂.ofConv =
      (Algebra.TensorProduct.includeRight : H' →ₐ[k] A' ⊗[k] H').comp (π : H →ₐ[k] H') := by
    refine congrArg WithConv.ofConv (a₁ := toConv (Sh.comp g₂.ofConv))
      (a₂ := toConv ((Algebra.TensorProduct.includeRight : H' →ₐ[k] A' ⊗[k] H').comp
        (π : H →ₐ[k] H'))) ?_
    refine (T.isTorsor.existsUnique_act_eq (Sh.comp (x₂.comp mk)) (Sh.comp (y₂.comp mk)) fun b ↦
      congrArg Sh (hxy₂ b)).unique ?_ ?_
    · rw [← T.isAlgebraCoaction.comp_act, hg₂]
    · refine AlgHom.ext fun a ↦ ?_
      rw [T.isAlgebraCoaction.act_apply]
      simp only [AlgHom.comp_apply, hShy, ← AlgHom.comp_assoc, hShx]
      induction T.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c => simp
  have h₁ : Ψ₂.comp Sh = AlgHom.id k _ := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun a ↦ ?_
    · show Ψ₂ (Sh (x₂ a)) = x₂ a
      rw [show Sh (x₂ a) = a ⊗ₜ 1 from DFunLike.congr_fun hShx a]
      simp [Ψ₂]
    · obtain ⟨a, rfl⟩ := hmk a
      show Ψ₂ (Sh (y₂ (mk a))) = y₂ (mk a)
      rw [hShy]
      refine Eq.trans ?_ (DFunLike.congr_fun hg₂ a)
      rw [T.isAlgebraCoaction.act_apply]
      induction T.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c => simp [Ψ₂, hgb]
  have h₂ : Sh.comp Ψ₂ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext' fun a h ↦ ?_
    obtain ⟨h, rfl⟩ := hπ h
    have e₁ : Sh (x₂ a) = a ⊗ₜ 1 := DFunLike.congr_fun hShx a
    have e₂ : Sh (g₂.ofConv h) = 1 ⊗ₜ π h := DFunLike.congr_fun hShg h
    simp [Ψ₂, hgb, e₁, e₂]
  have hbij : Function.Bijective (hP.relShear hinv) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨Ψ₂, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩
  let U : AffineTorsor k H' B :=
    { A := A'
      coaction := P
      isAlgebraCoaction := hP
      isTorsor := ⟨hinv, hffA, hbij⟩ }
  exact ⟨U, ⟨mk, hPmk, fun _ ↦ rfl⟩, hmk, Ideal.Quotient.mkₐ_ker k I⟩

variable {B' : Type u} [CommRing B'] [Algebra k B']

/-- **Maps of torsors restrict to reductions that contain their orbit points.** -/
theorem existsUnique_map_reduction {U : AffineTorsor k H' B}
    {r : HomAlong π (AlgHom.id k B) T U} (hr : Function.Surjective r.toAlgHom)
    (hker : RingHom.ker r.toAlgHom = O.pointIdeal ψ) {χ : B →ₐ[k] B'} {T₁ : AffineTorsor k H B'}
    {U₁ : AffineTorsor k H' B'} (r₁ : HomAlong π (AlgHom.id k B') T₁ U₁)
    (h : AffineTorsor.Hom χ T T₁)
    (hψ : ∀ x : O.Q, r₁.toAlgHom (h.toAlgHom (ψ x)) =
      algebraMap k U₁.A (counit (R := k) (x : H))) :
    ∃! h' : AffineTorsor.Hom χ U U₁,
      h'.toAlgHom.comp r.toAlgHom = r₁.toAlgHom.comp h.toAlgHom := by
  have hle : RingHom.ker r.toAlgHom ≤ RingHom.ker (r₁.toAlgHom.comp h.toAlgHom) := by
    rw [hker, pointIdeal, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    simp [hψ]
  let f := AlgHom.liftOfSurjective r.toAlgHom hr (r₁.toAlgHom.comp h.toAlgHom) hle
  have hf : ∀ a, f (r.toAlgHom a) = r₁.toAlgHom (h.toAlgHom a) :=
    AlgHom.liftOfSurjective_apply _ hr _ hle
  refine ⟨⟨f, LinearMap.ext fun y ↦ ?_, fun b ↦ ?_⟩, AlgHom.ext hf, fun h' hh' ↦
    AffineTorsor.Hom.ext (AlgHom.ext fun y ↦ ?_)⟩
  · obtain ⟨a, rfl⟩ := hr y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, r.coact_apply, hf, r₁.coact_apply]
    rw [← AlgHom.toLinearMap_apply h.toAlgHom, ← h.isEquivariant.apply a]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp [hf]
  · rw [show algebraMap B U.A b = r.toAlgHom (algebraMap B T.A b) from
      (r.map_algebraMap b).symm, hf, h.map_algebraMap, r₁.map_algebraMap]
    rfl
  · obtain ⟨a, rfl⟩ := hr y
    rw [hf]
    exact DFunLike.congr_fun hh' a

end LanglandsSpectral.OrbitChart
