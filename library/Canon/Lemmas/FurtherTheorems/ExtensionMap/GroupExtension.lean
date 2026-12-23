/-
Graded vector spaces as an extension, and its conjugates.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Component
import Canon.Lemmas.TensorCat.GradedExtension.Reindex
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.TC.Vect
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Extensions by graded vector spaces

* `FurtherTheorems.groupExtension`: the vector spaces graded by `Γ` as an extension by `H` of those
  graded by `N`, for an exact sequence `N → Γ → H` of groups with `Γ` finite.
* `FurtherTheorems.not_isEquivalent_reindex_conj`: for a semidirect product, conjugation of the
  degrees gives another extension when it changes the action on `N`.
* `FurtherTheorems.not_isEquivalent_component_regular`: for a semidirect product, a component on which
  the two actions of `N` differ is not the trivial bimodule category.
* `FurtherTheorems.signExtension`: the functions from three letters to the signs, extended by the
  permutations of the letters.
-/

noncomputable section

universe t

namespace FurtherTheorems

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

variable (k : Type) [Field k] {N Γ : Type} [Group N] [Finite N] [Group Γ] [Finite Γ] {H : Type t}
  [Group H]

/-- The vector spaces graded by a group, with trivial associator. -/
abbrev gradedVect (N : Type) [Group N] [Finite N] : FinTensorCat.{0, 0, 1} k :=
  FinTensorCat.vecG k (1 : groupCohomology.mulCocycles₃ N kˣ)

/-- Relabelling degrees along a homomorphism of groups. -/
def relabelAlong (f : N →* Γ) : (gradedVect k N).carrier ⥤ (gradedVect k Γ).carrier :=
  VecG.pushforward (ωH := 1) (ωG := 1) ⟨f, fun _ _ _ => rfl⟩

instance (f : N →* Γ) : (relabelAlong k f).Monoidal :=
  inferInstanceAs (VecG.pushforward _).Monoidal

instance (f : N →* Γ) : (relabelAlong k f).Additive :=
  inferInstanceAs (VecG.pushforward _).Additive

instance (f : N →* Γ) : (relabelAlong k f).Linear k :=
  inferInstanceAs ((VecG.pushforward _).Linear k)

instance (f : N →* Γ) : (relabelAlong k f).Faithful :=
  inferInstanceAs (VecG.pushforward _).Faithful

/-- The grading of the vector spaces graded by `Γ` by the values of a homomorphism. -/
def valueGrading (φ : Γ →* H) : Grading H (gradedVect k Γ).carrier :=
  VecG.gradingOfHom φ

/-- The extension of the vector spaces graded by `N` that an exact sequence `N → Γ → H` defines. -/
def groupExtension (φ : Γ →* H) (hφ : Function.Surjective φ) (f : N →* Γ)
    (hf : Function.Injective f) (hex : ∀ a, φ a = 1 ↔ a ∈ Set.range f) :
    GradedExtension (gradedVect k N) H :=
  have hF : ∀ X, (valueGrading k φ).component 1 ((relabelAlong k f).obj X) :=
    fun X i => (hex _).2 ⟨X.deg i, rfl⟩
  letI := SubcategoryLift.monoidal ((valueGrading k φ).component 1) (relabelAlong k f) hF
  haveI := SubcategoryLift.additive ((valueGrading k φ).component 1) (relabelAlong k f) hF
  haveI := SubcategoryLift.linear (k := k) ((valueGrading k φ).component 1) (relabelAlong k f) hF
  haveI : (relabelAlong k f).Full := VecG.pushforward_full _ hf
  haveI : (((valueGrading k φ).component 1).lift (relabelAlong k f) hF).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (VecG.essImage_pushforward_iff (ωH := 1) ⟨f, fun _ _ _ => rfl⟩ Y.obj).2
      fun i => (hex _).1 (Y.property i)
    exact ⟨X, ⟨((valueGrading k φ).component 1).isoMk e⟩⟩⟩
  haveI : (((valueGrading k φ).component 1).lift (relabelAlong k f) hF).IsEquivalence := { }
  { total := gradedVect k Γ
    isFusion := VecG.isFusion
    grading := valueGrading k φ
    isFaithful := (VecG.gradingOfHom_isFaithful_iff φ).2 hφ
    ι := ((valueGrading k φ).component 1).lift (relabelAlong k f) hF
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

section Semidirect

open SemidirectProduct

variable {N H : Type} [CommGroup N] [Finite N] [Group H] [Finite H] (a : H →* MulAut N)

instance : Finite (N ⋊[a] H) :=
  Finite.of_equiv _ equivProd.symm

/-- The extension by `H`, in any universe, of the vector spaces graded by `N` that a semidirect
product defines. -/
def semidirectExtension : GradedExtension (gradedVect k N) (ULift.{t} H) :=
  groupExtension k (MulEquiv.ulift.symm.toMonoidHom.comp (rightHom : N ⋊[a] H →* H))
    (MulEquiv.ulift.symm.surjective.comp rightHom_surjective) inl inl_injective fun x => by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, EmbeddingLike.map_eq_one_iff,
        ← MonoidHom.mem_ker, ← range_inl_eq_ker_rightHom]
      rfl

/-- Conjugating the degrees gives another extension when this changes the action on `N`. -/
theorem not_isEquivalent_reindex_conj {g₀ g : H} {n : N} (hn : a g n = n)
    (hn' : a (g₀⁻¹ * g * g₀) n ≠ n) :
    ¬ (semidirectExtension.{t} k a).IsEquivalent
      ((semidirectExtension k a).reindex (MulAut.conj (ULift.up g₀))) := by
  rintro ⟨F, hM, hF, hE, hdeg, α, -⟩
  let ω : groupCohomology.mulCocycles₃ (N ⋊[a] H) kˣ := 1
  let F' : VecG k ω ⥤ VecG k ω := F
  let _ : F'.Monoidal := hM
  have : F'.IsEquivalence := hE
  have : F'.Additive := hF.additive
  have : F'.Linear k := hF.linear
  let x : VecG k ω := VecG.single k ω (inr g)
  let c : (gradedVect k N).carrier := VecG.single k (1 : groupCohomology.mulCocycles₃ N kˣ) n
  let y : VecG k ω := VecG.single k ω (inl n)
  obtain ⟨u⟩ := VecG.nonempty_unique_ι_obj_single F' (inr g : N ⋊[a] H)
  have hcomm : (inl n : N ⋊[a] H) * inr g = inr g * inl n := by
    have h := inl_aut (φ := a) g n
    rw [hn, map_inv] at h
    exact eq_mul_inv_iff_mul_eq.1 h
  let p : y ⊗ x ≅ x ⊗ y := VecG.monoIso (Equiv.prodComm _ _) (fun _ => hcomm.symm) fun _ => 1
  let q : F'.obj y ≅ y := α.app c
  let e : y ⊗ F'.obj x ≅ F'.obj x ⊗ y :=
    whiskerRightIso q.symm (F'.obj x) ≪≫ Functor.Monoidal.μIso F' y x ≪≫ F'.mapIso p ≪≫
      (Functor.Monoidal.μIso F' x y).symm ≪≫ whiskerLeftIso (F'.obj x) q
  obtain ⟨⟨_, i⟩, hi⟩ := VecG.exists_deg_eq_of_iso e (u.default, PUnit.unit)
  have hx : ((F'.obj x).deg u.default).right = g₀⁻¹ * g * g₀ := by
    have h := hdeg (ULift.up g) x (fun _ => congrArg ULift.up (rightHom_inr g)) u.default
    refine (congrArg ULift.down h).trans ?_
    simp
  have key : (inl n : N ⋊[a] H) * (F'.obj x).deg u.default = (F'.obj x).deg u.default * inl n := by
    obtain rfl : i = u.default := u.uniq i
    exact hi
  have h := congrArg left key
  rw [mul_left, mul_left, left_inl, right_inl, map_one, MulAut.one_apply, hx, mul_comm] at h
  exact hn' (mul_left_cancel h).symm

/-- A component on which the two actions of `N` differ is not `C` as a bimodule category. -/
theorem not_isEquivalent_component_regular {g : H} {n : N} (hn : a g n ≠ n) :
    ¬ ((semidirectExtension.{t} k a).component (ULift.up g)).IsEquivalent
      (FinBimodCat.regular (gradedVect k N)) := by
  rintro ⟨F, hF⟩
  let M := (semidirectExtension.{t} k a).component (ULift.up g)
  let ω : groupCohomology.mulCocycles₃ (N ⋊[a] H) kˣ := 1
  let x : M.carrier := ⟨VecG.single k ω (inr g), fun _ => congrArg ULift.up (rightHom_inr g)⟩
  let c : (gradedVect k N).carrier := VecG.single k (1 : groupCohomology.mulCocycles₃ N kˣ) n
  have p : ∀ m : (gradedVect k N).carrier, c ⊗ m ≅ m ⊗ c := fun m =>
    VecG.monoIso (Equiv.prodComm _ _) (fun _ => mul_comm _ _) fun _ => 1
  let q : F.toFunctor.obj (c ⊙ₗ x) ≅ F.toFunctor.obj (x ⊙ᵣ c) :=
    (Functor.LeftLinear.μₗIso F.toFunctor c x).symm ≪≫ p (F.toFunctor.obj x) ≪≫
      Functor.RightLinear.μᵣIso F.toFunctor x c
  let e : VecG.single k ω (inl n) ⊗ VecG.single k ω (inr g) ≅
      VecG.single k ω (inr g) ⊗ VecG.single k ω (inl n) :=
    ((semidirectExtension.{t} k a).grading.component (ULift.up g)).ι.mapIso
      (F.toFunctor.preimageIso q)
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e (PUnit.unit, PUnit.unit)
  have h : (inl n : N ⋊[a] H) * inr g = inr g * inl n := hi
  have h' := congrArg left h
  rw [mul_left, mul_left, left_inl, left_inr, map_one, mul_one, one_mul] at h'
  exact hn h'.symm

end Semidirect

/-- The functions from three letters to the signs, extended by the permutations of the letters. -/
def signExtension : GradedExtension (gradedVect k (Fin 3 → ℤˣ)) (ULift.{t} (Equiv.Perm (Fin 3))) :=
  semidirectExtension k mulAutArrow

/-- Its conjugate by a transposition. -/
def signExtensionConj :
    GradedExtension (gradedVect k (Fin 3 → ℤˣ)) (ULift.{t} (Equiv.Perm (Fin 3))) :=
  (signExtension k).reindex (MulAut.conj (ULift.up (Equiv.swap 1 2)))

/-- The component of a transposition is a twisted bimodule category. -/
theorem not_isEquivalent_component_signExtension :
    ¬ ((signExtension.{t} k).component (ULift.up (Equiv.swap 0 1))).IsEquivalent
      (FinBimodCat.regular (gradedVect k (Fin 3 → ℤˣ))) :=
  not_isEquivalent_component_regular k (N := Fin 3 → ℤˣ) (H := Equiv.Perm (Fin 3)) mulAutArrow
    (g := Equiv.swap 0 1) (n := Pi.mulSingle 0 (-1)) (by decide)

/-- The two are not equivalent. -/
theorem not_isEquivalent_signExtensionConj :
    ¬ (signExtension.{t} k).IsEquivalent (signExtensionConj k) :=
  not_isEquivalent_reindex_conj k (N := Fin 3 → ℤˣ) (H := Equiv.Perm (Fin 3)) mulAutArrow
    (g₀ := Equiv.swap 1 2) (g := Equiv.swap 0 1) (n := Pi.mulSingle 2 (-1)) (by decide) (by decide)

end FurtherTheorems

end
