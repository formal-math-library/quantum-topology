/-
The vector space of a super vector space, with its parity.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperFibre
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.TensorCat.SuperTensorProduct

/-!
# The fibre functor of super vector spaces

Forgetting the degree is a monoidal functor from super vector spaces to vector spaces. It turns
the braiding, corrected by the sign of two odd vectors, into the exchange of tensor factors.

* `FurtherProofs.EmergentFermions.exists_superVec_fibre`: these facts.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology
open scoped TensorProduct

universe v

namespace FurtherProofs.EmergentFermions

variable (k : Type v) [Field k]

/-- The sign character of the group with two elements. -/
def signHom : Multiplicative (ZMod 2) →* kˣ where
  toFun a := VecG.zsign k a.toAdd
  map_one' := VecG.zsign_zero k
  map_mul' _ _ := VecG.zsign_add k _ _

/-- The sign of a degree has square one. -/
theorem signHom_mul_self (a : Multiplicative (ZMod 2)) :
    (signHom k a : k) * (signHom k a : k) = 1 := by
  have h : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  rw [← Units.val_mul, ← map_mul, h, map_one, Units.val_one]

/-- The signs of the degrees `a` and `b` determine the sign of the exchange. -/
theorem half_signs [CharZero k] (a b : Multiplicative (ZMod 2)) :
    (2 : k)⁻¹ * (1 + (signHom k a : k) + (signHom k b : k) -
      (signHom k a : k) * (signHom k b : k)) * ((VecG.sVecCocycle k).1.2 a b : k) = 1 := by
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = .ofAdd 1 := by decide
  have h1 : signHom k (.ofAdd 1) = -1 := VecG.zsign_one k
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [VecG.sVecCocycle_braid, h1, VecG.zsign_zero, VecG.zsign_one] <;> norm_num

/-- Super vector spaces, as graded vector spaces. -/
abbrev SVec := VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))

/-- The parity involution of super vector spaces. -/
def parityMap : 𝟭 (SVec k) ⟶ 𝟭 (SVec k) where
  app X := (VecG.characterAut (signHom k) X).hom
  naturality _ _ f := VecG.characterAut_hom_naturality (signHom k) f

theorem mat_parityMap (X : SVec k) (i j : X.ι) :
    VecG.mat ((parityMap k).app X) i j = if i = j then (signHom k (X.deg i) : k) else 0 := rfl

theorem parityMap_unit : (parityMap k).app (𝟙_ (SVec k)) = 𝟙 _ :=
  VecG.hom_ext fun i j => by
    rw [mat_parityMap, VecG.mat_id, Matrix.one_apply]
    congr 1

theorem parityMap_tensor (X Y : SVec k) :
    (parityMap k).app (X ⊗ Y) = (parityMap k).app X ⊗ₘ (parityMap k).app Y :=
  VecG.characterAut_hom_tensor (signHom k) X Y

theorem parityMap_comp_self (X : SVec k) :
    (parityMap k).app X ≫ (parityMap k).app X = 𝟙 X := by
  refine (VecG.mono_comp_mono _ (VecG.Obj.DegPreserving.refl X) _ _
    (VecG.Obj.DegPreserving.refl X) _).trans ((VecG.mono_congr (fun _ => rfl) fun i => ?_).trans
      (VecG.id_eq_mono X).symm)
  exact signHom_mul_self k (X.deg i)

theorem parityMap_odd : (parityMap k).app (VecG.single k _ (Multiplicative.ofAdd 1) : SVec k) =
    -𝟙 _ := by
  refine VecG.hom_ext fun i j => ?_
  rw [mat_parityMap, VecG.mat_neg, VecG.mat_id, Matrix.neg_apply, Matrix.one_apply]
  have h1 : (signHom k (.ofAdd 1) : k) = -1 := by
    rw [show signHom k (.ofAdd 1) = -1 from VecG.zsign_one k, Units.val_neg, Units.val_one]
  have hij : i = j := Subsingleton.elim (α := PUnit) i j
  rw [if_pos hij, if_pos hij]
  exact h1

theorem mat_signTwist_parityMap (X Y : SVec k) (i i' : X.ι) (j j' : Y.ι) :
    VecG.mat (signTwist k ((parityMap k).app X) ((parityMap k).app Y)) (i, j) (i', j') =
      if i = i' ∧ j = j' then (2 : k)⁻¹ * (1 + (signHom k (X.deg i) : k) +
        (signHom k (Y.deg j) : k) - (signHom k (X.deg i) : k) * (signHom k (Y.deg j) : k))
      else 0 := by
  rw [signTwist, signPoly, ← MonoidalCategory.tensorHom_def]
  have h1 : VecG.mat (𝟙 (X ⊗ Y)) (i, j) (i', j') = if i = i' ∧ j = j' then 1 else 0 :=
    (Matrix.one_apply).trans (if_congr Prod.mk_inj rfl rfl)
  have h2 := VecG.mat_whiskerRight ((parityMap k).app X) Y (i, j) (i', j')
  have h3 := VecG.mat_whiskerLeft X ((parityMap k).app Y) (i, j) (i', j')
  have h4 := VecG.mat_tensorHom ((parityMap k).app X) ((parityMap k).app Y) (i, j) (i', j')
  rw [mat_parityMap] at h2 h3
  rw [mat_parityMap, mat_parityMap] at h4
  refine (congrArg ((2 : k)⁻¹ * ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2)
    h3) h4)).trans ?_
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

theorem signTwist_parityMap_comp_braiding [CharZero k] (X Y : SVec k) :
    signTwist k ((parityMap k).app X) ((parityMap k).app Y) ≫ (β_ X Y).hom =
      VecG.mono (Equiv.prodComm X.ι Y.ι) (VecG.degPreserving_prodComm X Y) fun _ => 1 := by
  refine VecG.hom_ext ?_
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [VecG.braiding_hom_eq]
  refine (VecG.mat_comp_mono _ _ _ _ _ _).trans ((congrArg (· * _)
    (mat_signTwist_parityMap k X Y i i' j j')).trans (Eq.trans ?_
      (VecG.mat_mono_apply _ _ _ _ _).symm))
  change _ * ((VecG.sVecCocycle k).1.2 (X.deg i') (Y.deg j') : k) =
    if (j, i) = (j', i') then (1 : k) else 0
  by_cases h : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
    exact half_signs k _ _
  · rw [if_neg h, if_neg fun h' => h ⟨(Prod.mk_inj.1 h').2, (Prod.mk_inj.1 h').1⟩, zero_mul]

/-- **The fibre functor of super vector spaces.** -/
theorem exists_superVec_fibre [CharZero k] :
    ∃ (V : (SuperVec k).1 ⥤ ModuleCat.{v} k) (_ : V.Monoidal)
      (π : 𝟭 (SuperVec k).1 ⟶ 𝟭 (SuperVec k).1), IsSuperFibre k V π ∧
        π.app (SuperVec.fermionLine k) = -𝟙 _ := by
  let V : SVec k ⥤ ModuleCat.{v} k := VecG.toModuleCat _
  let hV : V.Monoidal := (VecG.toModuleCatCoreMonoidal fun _ _ _ => rfl).toMonoidal
  have h1 : NatTrans.IsMonoidal (parityMap k) :=
    { unit := (Category.id_comp _).trans (parityMap_unit k)
      tensor := fun X Y => (Category.id_comp _).trans ((parityMap_tensor k X Y).trans
        (Category.comp_id _).symm) }
  have h2 : parityMap k ≫ parityMap k = 𝟙 _ :=
    NatTrans.ext (funext fun X => parityMap_comp_self k X)
  suffices h : IsSuperFibre k V (parityMap k) from ⟨V, hV, parityMap k, h, parityMap_odd k⟩
  refine ⟨inferInstanceAs (VecG.toModuleCat _).Additive,
    inferInstanceAs ((VecG.toModuleCat _).Linear k), inferInstanceAs (VecG.toModuleCat _).Faithful,
    fun X => (inferInstance : Module.Finite k (X.ι → k)), h1, h2, fun X Y => ?_⟩
  refine (congrArg (fun t => Functor.LaxMonoidal.μ V X Y ≫ V.map t)
    (signTwist_parityMap_comp_braiding k X Y)).trans ?_
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (x : X.ι → k) (y : Y.ι → k)
  funext (q : Y.ι × X.ι)
  refine (VecG.toLinearMapRight'_monomial_apply (Equiv.prodComm X.ι Y.ι) _ _ q).trans ?_
  change VecG.piTensorEquiv X.ι Y.ι (x ⊗ₜ[k] y) (q.2, q.1) * 1 =
    VecG.piTensorEquiv Y.ι X.ι (y ⊗ₜ[k] x) q
  rw [VecG.piTensorEquiv_tmul, VecG.piTensorEquiv_tmul, mul_one, mul_comm]

end FurtherProofs.EmergentFermions
