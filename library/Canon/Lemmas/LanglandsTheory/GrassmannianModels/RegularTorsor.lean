import Canon.Lemmas.AffineGroup.Torsor.Hom

/-!
# A section of an affine torsor trivialises it

The functions on an affine group form a torsor over the ground field under translation, and a
torsor with a section receives a map from it carrying the unit point to the section.

Original citation: Waterhouse, Introduction to Affine Group Schemes.
See more: Stacks Project, Tag 0499.

## Main results

* `LanglandsTheory.GrassmannianModels.regularTorsor`: the group as a torsor over the ground field.
* `LanglandsTheory.GrassmannianModels.exists_trivialisation_of_section`: the trivialisation.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct WithConv RightComodule

namespace LanglandsTheory.GrassmannianModels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- Translation of a group on itself is by maps of algebras. -/
private theorem isAlgebraCoaction_self : (RightComodule.self k H).IsAlgebraCoaction :=
  ⟨Bialgebra.comul_one, Bialgebra.comul_mul⟩

/-- On points, the translation is the product. -/
private theorem act_self {T : Type u} [CommRing T] [Algebra k T] (x : H →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) :
    (isAlgebraCoaction_self k H).act x g = (toConv x * g).ofConv := by
  refine AlgHom.ext fun c => ?_
  rw [IsAlgebraCoaction.act_apply, AlgHom.convMul_apply]
  show Algebra.TensorProduct.lift x g.ofConv _ (Coalgebra.comul c) = _
  induction Coalgebra.comul (R := k) c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

variable (k H) in
/-- Translation of a group on itself is simply transitive. -/
private theorem isTorsor_self : (isAlgebraCoaction_self k H).IsTorsor k := by
  have hinv : (RightComodule.self k H).IsInvariantOver k := fun c => by
    rw [mem_invariants]
    show Coalgebra.comul (algebraMap k H c) = algebraMap k H c ⊗ₜ 1
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply]
  have : Nontrivial H := nontrivial_of_ne (1 : H) 0 fun h => one_ne_zero <|
    (Bialgebra.counit_one (R := k) (A := H)).symm.trans ((congrArg _ h).trans (map_zero _))
  refine ⟨hinv, inferInstance, ?_⟩
  let Φ : H ⊗[k] H →ₐ[k] H ⊗[k] H := (isAlgebraCoaction_self k H).relShear hinv
  let L : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeLeft
  let R : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  let Ψ : H ⊗[k] H →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.lift L.ofConv (L⁻¹ * R).ofConv fun _ _ => Commute.all _ _
  have hΦL : toConv (Φ.comp L.ofConv) = L :=
    ofConv_injective <| AlgHom.ext fun a => by
      simp [Φ, L, (isAlgebraCoaction_self k H).coact_one]
  have hΦR : toConv (Φ.comp R.ofConv) = L * R := by
    refine ofConv_injective ?_
    rw [← toConv_ofConv L, ← act_self, ← (isAlgebraCoaction_self k H).algHom_eq_act]
    exact AlgHom.ext fun a => by
      simp [Φ, R, ← Algebra.TensorProduct.one_def]
  have hΨL : toConv (Ψ.comp L.ofConv) = L := ofConv_injective <| AlgHom.ext fun a => by simp [Ψ, L]
  have hΨR : toConv (Ψ.comp R.ofConv) = L⁻¹ * R :=
    ofConv_injective <| AlgHom.ext fun a => by simp [Ψ, R]
  have hmul : ∀ (φ : H ⊗[k] H →ₐ[k] H ⊗[k] H) (f g : WithConv (H →ₐ[k] H ⊗[k] H)),
      toConv (φ.comp (f * g).ofConv) = toConv (φ.comp f.ofConv) * toConv (φ.comp g.ofConv) :=
    fun φ f g => ofConv_injective (AlgHom.comp_convMul_distrib φ f g)
  have h₁ : Φ.comp Ψ = AlgHom.id k _ := by
    have e : toConv (Φ.comp (L⁻¹ * R).ofConv) = R := by
      rw [hmul, hΦR, ← mul_assoc]
      exact (congrArg (· * R) ((congrArg (· * L) (congrArg (·⁻¹) hΦL)).trans
        (inv_mul_cancel L))).trans (one_mul R)
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, AlgHom.id_comp]
      exact (congrArg Φ.comp (congrArg ofConv hΨL)).trans (congrArg ofConv hΦL)
    · exact (congrArg Φ.comp (congrArg ofConv hΨR)).trans (congrArg ofConv e)
  have h₂ : Ψ.comp Φ = AlgHom.id k _ := by
    have e : toConv (Ψ.comp (L * R).ofConv) = R := by
      rw [hmul, hΨL, hΨR, ← mul_assoc]
      exact (congrArg (· * R) (mul_inv_cancel L)).trans (one_mul R)
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, AlgHom.id_comp]
      exact (congrArg Ψ.comp (congrArg ofConv hΦL)).trans (congrArg ofConv hΨL)
    · exact (congrArg Ψ.comp (congrArg ofConv hΦR)).trans (congrArg ofConv e)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨Ψ, fun z => DFunLike.congr_fun h₂ z, fun z => DFunLike.congr_fun h₁ z⟩

variable (k H) in
/-- The group as a torsor over the ground field. -/
abbrev regularTorsor : AffineTorsor k H k where
  A := H
  coaction := RightComodule.self k H
  isAlgebraCoaction := isAlgebraCoaction_self k H
  isTorsor := isTorsor_self k H

/-- A section of a torsor carries the point of its trivialisation to the unit. -/
theorem exists_trivialisation_of_section {B : Type u} [CommRing B] [Algebra k B]
    (U : AffineTorsor k H B) (s : U.A →ₐ[k] B) (hs : ∀ b, s (algebraMap B U.A b) = b) :
    ∃ φ : AffineTorsor.Hom (Algebra.ofId k B) (regularTorsor k H) U,
      s.comp φ.toAlgHom = (1 : WithConv (H →ₐ[k] B)).ofConv := by
  set hP := U.isAlgebraCoaction
  let x : U.A →ₐ[k] U.A := (IsScalarTower.toAlgHom k B U.A).comp s
  have hx : ∀ b, x (algebraMap B U.A b) = AlgHom.id k U.A (algebraMap B U.A b) := fun b =>
    congrArg (algebraMap B U.A) (hs b)
  let γ := U.isTorsor.translation x (AlgHom.id k U.A) hx
  have hγ : hP.act x γ = AlgHom.id k U.A := U.isTorsor.act_translation x _ hx
  let L : U.A →ₐ[k] U.A ⊗[k] H := Algebra.TensorProduct.includeLeft
  have hρx : hP.algHom.comp x = L.comp x := AlgHom.ext fun a =>
    mem_invariants.mp (U.isTorsor.isInvariantOver _)
  have hcov : toConv (hP.algHom.comp γ.ofConv) =
      toConv (L.comp γ.ofConv) * toConv Algebra.TensorProduct.includeRight := by
    refine (U.isTorsor.existsUnique_act_eq (L.comp x) hP.algHom fun b => ?_).unique ?_ ?_
    · show L (x (algebraMap B U.A b)) = _
      rw [hx]
      exact (mem_invariants.mp (U.isTorsor.isInvariantOver b)).symm
    · rw [← hρx, ← hP.comp_act, hγ, AlgHom.comp_id]
    · rw [← hP.act_act, ← hP.comp_act, hγ, AlgHom.comp_id]
      exact hP.algHom_eq_act.symm
  have heq : (RightComodule.self k H).IsEquivariant U.coaction γ.ofConv.toLinearMap := by
    refine LinearMap.ext fun c => ?_
    have h := DFunLike.congr_fun (congrArg ofConv hcov) c
    rw [← act_self, IsAlgebraCoaction.act_apply] at h
    refine Eq.trans ?_ h.symm
    simp only [LinearMap.comp_apply]
    generalize (RightComodule.self k H).coact c = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L]
    | add y z hy hz => simp only [map_add, hy, hz]
  refine ⟨⟨γ.ofConv, heq, fun c => (γ.ofConv.commutes c).trans
    (IsScalarTower.algebraMap_apply k B U.A c)⟩, toConv_injective ?_⟩
  refine (U.isTorsor.existsUnique_act_eq s s fun _ => rfl).unique ?_ (hP.act_one s)
  have h := congrArg (s.comp ·) hγ
  rw [hP.comp_act, AlgHom.comp_id] at h
  refine (congrArg (fun y => hP.act y _) ?_).trans h
  exact AlgHom.ext fun a => (hs (s a)).symm

end LanglandsTheory.GrassmannianModels

end
