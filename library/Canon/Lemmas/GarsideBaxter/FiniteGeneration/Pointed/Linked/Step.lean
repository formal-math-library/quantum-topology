import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# One component over the smaller ones

The universal realisation up to the level `n + 1` is, as a vector space, the tensor product of the
algebra of the component `n` with the realisation up to `n`.  The generators of the component act
on the left factor; those below it act by their scaling, corrected by the combination of
derivations of `Linked.Basic`.  This is a realisation, which gives the inverse of the product map.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.oldOp`: the action of a smaller generator.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.stepEquiv`: the decomposition.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.isRealisation_stepOp`: the tensor product is a
  realisation.
-/

noncomputable section

open FreeAlgebra
open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed

namespace Linking

variable {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι]
  {D : Datum k Γ ι} (S : Linking D) (n : ℕ)

/-- The component times the smaller realisation. -/
abbrev StepSpace := S.ComponentAlgebra n ⊗[k] S.LinkedAlgebra n

/-- The scaling by one is the identity of a component. -/
theorem scale_one (b : S.ComponentAlgebra n) : S.scale n (fun _ => 1) b = b := by
  obtain ⟨u, rfl⟩ := S.componentMk_surjective n b
  rw [scale_mk, ← Pi.one_def, scaleHom_one]

/-- Scalings of a component compose. -/
theorem scale_scale (c c' : ι → k) (b : S.ComponentAlgebra n) :
    S.scale n c (S.scale n c' b) = S.scale n (fun i => c i * c' i) b := by
  obtain ⟨u, rfl⟩ := S.componentMk_surjective n b
  simp only [scale_mk, scaleHom_scaleHom, Pi.mul_def]

/-- The component acting on the left factor. -/
def newOp : S.ComponentAlgebra n →ₐ[k] Module.End k (S.StepSpace n) :=
  (Module.End.rTensorAlgHom k (S.ComponentAlgebra n) (S.LinkedAlgebra n)).comp
    (Algebra.lmul k (S.ComponentAlgebra n))

/-- The action of the component on a pure tensor. -/
@[simp]
theorem newOp_tmul (b b' : S.ComponentAlgebra n) (a : S.LinkedAlgebra n) :
    S.newOp n b (b' ⊗ₜ a) = (b * b') ⊗ₜ a := rfl

/-- The scalars of the characters at a group element. -/
def charValues (D : Datum k Γ ι) (μ : Γ) (i : ι) : k := D.χ i μ

/-- The group acting on both factors. -/
def groupOp : Γ →* Module.End k (S.StepSpace n) where
  toFun μ := TensorProduct.map (S.scale n (charValues D μ)).toLinearMap
    (LinearMap.mulLeft k (S.group n μ))
  map_one' := TensorProduct.ext' fun b a => by
    have h : charValues D 1 = fun _ => 1 := funext fun i => by simp [charValues]
    simp [h, S.scale_one]
  map_mul' μ ν := TensorProduct.ext' fun b a => by
    have h : charValues D (μ * ν) = fun i => charValues D μ i * charValues D ν i :=
      funext fun i => by simp [charValues]
    simp [h, S.scale_scale]

/-- The action of the group on a pure tensor. -/
@[simp]
theorem groupOp_tmul (μ : Γ) (b : S.ComponentAlgebra n) (a : S.LinkedAlgebra n) :
    S.groupOp n μ (b ⊗ₜ a) = S.scale n (charValues D μ) b ⊗ₜ (S.group n μ * a) := rfl

/-- The group commutes with the component by the scaling. -/
theorem groupOp_mul_newOp (μ : Γ) (b : S.ComponentAlgebra n) :
    S.groupOp n μ * S.newOp n b = S.newOp n (S.scale n (charValues D μ) b) * S.groupOp n μ :=
  TensorProduct.ext' fun b' a => by simp

/-- The group commutes with a new generator by its character. -/
theorem groupOp_mul_newOp_ι (μ : Γ) (j : ι) :
    S.groupOp n μ * S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) =
      (D.χ j μ : k) • (S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) * S.groupOp n μ) := by
  rw [groupOp_mul_newOp, scale_mk, scaleHom_ι, map_smul, map_smul, smul_mul_assoc]
  rfl

/-- The linking scalar of a smaller index with one of the component. -/
def stepCoef (i j : ι) : k := if S.comp i < n ∧ S.comp j = n then S.lam i j else 0

variable {S n} in
/-- A nonzero coefficient comes from a linked pair. -/
theorem of_stepCoef_ne_zero {i j : ι} (h : S.stepCoef n i j ≠ 0) :
    S.comp i < n ∧ S.comp j = n ∧ S.lam i j ≠ 0 := by
  unfold stepCoef at h
  split_ifs at h with h'
  · exact ⟨h'.1, h'.2, h⟩
  · exact absurd rfl h

/-- The matrix of a smaller generator moved past a word of the component. -/
def crossHom (i : ι) :
    FreeAlgebra k ι →ₐ[k] Matrix (Fin 2) (Fin 2) (Module.End k (S.StepSpace n)) :=
  lift k fun m => !![D.braiding i m • S.newOp n (S.componentMk n (FreeAlgebra.ι k m)),
    S.stepCoef n i m • (1 - S.groupOp n (D.g i * D.g m));
    0, S.newOp n (S.componentMk n (FreeAlgebra.ι k m))]

/-- The diagonal of the matrix, and the zero below it. -/
theorem crossHom_apply (i : ι) (u : FreeAlgebra k ι) :
    S.crossHom n i u 0 0 = S.newOp n (S.componentMk n (scaleHom (D.braiding i) u)) ∧
      S.crossHom n i u 1 0 = 0 ∧ S.crossHom n i u 1 1 = S.newOp n (S.componentMk n u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 j => simp [crossHom]
  | mul a b ha hb => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

variable [Fintype ι]

/-- The corner of the matrix is the combination of derivations. -/
theorem crossHom_eq_linkPart (i : ι) (u : FreeAlgebra k ι) :
    S.crossHom n i u 0 1 = linkPart D.braiding ((S.newOp n).comp (S.componentMk n))
      (S.stepCoef n i) (fun a => S.groupOp n (D.g i * D.g a)) (fun _ => 1) (D.braiding i) u := by
  refine eq_linkPart (Matrix.entryLinearMap k (Module.End k (S.StepSpace n)) 0 1 ∘ₗ
    (S.crossHom n i).toLinearMap) (fun x y => ?_) (fun m => by simp [crossHom]) (fun a m ha => ?_)
    (fun a m _ => ?_) u
  · simp [Matrix.mul_apply, Fin.sum_univ_two, S.crossHom_apply n i, ← Pi.one_def]
  · obtain ⟨hi, hj, hl⟩ := of_stepCoef_ne_zero ha
    by_cases hm : S.comp m = n
    · have h1 := S.edge i m (by omega)
      have h2 := braiding_mul_of_linked hl m
      congr 1
      linear_combination D.braiding i m * h2 - D.braiding m a * h1
    · simp [S.componentMk_ι n hm]
  · rw [one_smul, AlgHom.comp_apply, groupOp_mul_newOp_ι]
    congr 1
    simp [Datum.braiding]

/-- The matrix on the algebra of the component. -/
def crossLift (i : ι) :
    S.ComponentAlgebra n →ₐ[k] Matrix (Fin 2) (Fin 2) (Module.End k (S.StepSpace n)) :=
  componentLift (S.crossHom n i)
    (fun u hu => by
      obtain ⟨h₀, h₁, h₂⟩ := S.crossHom_apply n i u
      obtain ⟨r, hr⟩ := S.rel_scale u hu (D.braiding i)
      have h₃ : S.crossHom n i u 0 1 = 0 := by
        rw [crossHom_eq_linkPart]
        exact linkPart_eq_zero fun a _ => by simp [S.rel_leftD u hu, S.rel_rightD u hu]
      ext r s : 1
      fin_cases r <;> fin_cases s <;> simp [h₀, h₁, h₂, h₃, hr, S.componentMk_rel n hu])
    fun m hm => by
      rw [crossHom, lift_ι_apply, S.componentMk_ι n hm, stepCoef, if_neg fun h => hm h.2]
      ext r s : 1
      fin_cases r <;> fin_cases s <;> simp

/-- The correction of a smaller generator on the component. -/
def crossOp (i : ι) : S.ComponentAlgebra n →ₗ[k] Module.End k (S.StepSpace n) :=
  Matrix.entryLinearMap k (Module.End k (S.StepSpace n)) 0 1 ∘ₗ (S.crossLift n i).toLinearMap

/-- The action of a smaller generator. -/
def oldOp (i : ι) : Module.End k (S.StepSpace n) :=
  TensorProduct.map (S.scale n (D.braiding i)).toLinearMap (LinearMap.mulLeft k (S.gen n i)) +
    TensorProduct.lift (LinearMap.lcomp k (S.StepSpace n)
      (TensorProduct.mk k (S.ComponentAlgebra n) (S.LinkedAlgebra n) 1) ∘ₗ S.crossOp n i)

/-- The action of a smaller generator on a pure tensor. -/
theorem oldOp_tmul (i : ι) (b : S.ComponentAlgebra n) (a : S.LinkedAlgebra n) :
    S.oldOp n i (b ⊗ₜ a) =
      S.scale n (D.braiding i) b ⊗ₜ (S.gen n i * a) + S.crossOp n i b (1 ⊗ₜ a) := rfl

/-- The correction vanishes at one. -/
theorem crossOp_one (i : ι) : S.crossOp n i 1 = 0 := by
  simp [crossOp]

/-- A smaller generator on the right factor. -/
theorem oldOp_one_tmul (i : ι) (a : S.LinkedAlgebra n) :
    S.oldOp n i (1 ⊗ₜ a) = 1 ⊗ₜ (S.gen n i * a) := by
  simp [oldOp_tmul, crossOp_one]

/-- The linking relation between a smaller generator and one of the component. -/
theorem oldOp_mul_newOp (i j : ι) :
    S.oldOp n i * S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) =
      D.braiding i j • (S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) * S.oldOp n i) +
        S.stepCoef n i j • (1 - S.groupOp n (D.g i * D.g j)) := by
  refine TensorProduct.ext' fun b a => ?_
  have h : ∀ b', S.crossOp n i (S.componentMk n (FreeAlgebra.ι k j) * b') =
      D.braiding i j • (S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) * S.crossOp n i b') +
        (S.stepCoef n i j • (1 - S.groupOp n (D.g i * D.g j))) * S.newOp n b' := by
    intro b'
    obtain ⟨u, rfl⟩ := S.componentMk_surjective n b'
    rw [← map_mul]
    simp only [crossOp, crossLift, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      componentLift_mk, Matrix.entryLinearMap_apply]
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (S.crossHom_apply n i u).2.2]
    simp [crossHom]
  simp [oldOp_tmul, h, smul_add, TensorProduct.smul_tmul', add_assoc]

variable {S n} {P : Type*} [AddCommGroup P] [Module k P]

omit [Fintype ι] in
/-- Linear maps that agree on the right factor and stay equal after the generators of the
component are equal. -/
theorem ext_stepSpace {f g : S.StepSpace n →ₗ[k] P} (h1 : ∀ a, f (1 ⊗ₜ a) = g (1 ⊗ₜ a))
    (hι : ∀ j m, f m = g m → f (S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) m) =
      g (S.newOp n (S.componentMk n (FreeAlgebra.ι k j)) m)) : f = g := by
  have h : ∀ u m, f m = g m →
      f (S.newOp n (S.componentMk n u) m) = g (S.newOp n (S.componentMk n u) m) := by
    intro u
    induction u using FreeAlgebra.induction with
    | grade0 r =>
      intro m hm
      simp [hm]
    | grade1 j => exact hι j
    | mul x y hx hy =>
      intro m hm
      simp only [map_mul, Module.End.mul_apply]
      exact hx _ (hy m hm)
    | add x y hx hy =>
      intro m hm
      simp [hx m hm, hy m hm]
  refine TensorProduct.ext' fun b a => ?_
  obtain ⟨u, rfl⟩ := S.componentMk_surjective n b
  simpa using h u (1 ⊗ₜ a) (h1 a)

variable (S n)

/-- The group commutes with a smaller generator by its character. -/
theorem groupOp_mul_oldOp (μ : Γ) (i : ι) :
    S.groupOp n μ * S.oldOp n i = (D.χ i μ : k) • (S.oldOp n i * S.groupOp n μ) := by
  refine ext_stepSpace (fun a => ?_) fun j m hm => ?_
  · simp only [Module.End.mul_apply, LinearMap.smul_apply, oldOp_one_tmul, groupOp_tmul, map_one]
    rw [← TensorProduct.tmul_smul, ← mul_assoc, (S.isRealisation n).K_mul, smul_mul_assoc,
      mul_assoc]
  · set N := S.newOp n (S.componentMk n (FreeAlgebra.ι k j))
    have hK : ∀ μ m, S.groupOp n μ (N m) = (D.χ j μ : k) • N (S.groupOp n μ m) := fun μ m =>
      LinearMap.congr_fun (S.groupOp_mul_newOp_ι n μ j) m
    have hx : ∀ m, S.oldOp n i (N m) = D.braiding i j • N (S.oldOp n i m) +
        S.stepCoef n i j • (m - S.groupOp n (D.g i * D.g j) m) := fun m =>
      LinearMap.congr_fun (S.oldOp_mul_newOp n i j) m
    have hc : S.stepCoef n i j * ((D.χ i μ : k) * (D.χ j μ : k)) = S.stepCoef n i j := by
      by_cases h : S.stepCoef n i j = 0
      · simp [h]
      · rw [← Units.val_mul, ← MonoidHom.mul_apply, S.linked i j (of_stepCoef_ne_zero h).2.2,
          MonoidHom.one_apply, Units.val_one, mul_one]
    have hcomm : ∀ ν m, S.groupOp n μ (S.groupOp n ν m) = S.groupOp n ν (S.groupOp n μ m) :=
      fun ν m => by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm μ ν, map_mul, Module.End.mul_apply]
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at hm ⊢
    rw [hx, hK μ m, map_smul, hx, map_add, map_smul, map_smul, hK, hm, map_sub, hcomm]
    simp only [map_smul, smul_add, smul_smul]
    congr 1
    · congr 1
      ring
    · congr 1
      linear_combination -hc

/-- The smaller generators, zero from the component on. -/
def oldGen (i : ι) : Module.End k (S.StepSpace n) :=
  if S.comp i < n then S.oldOp n i else 0

/-- A word in smaller generators on the right factor. -/
theorem lift_oldGen_one_tmul (u : FreeAlgebra k ι) (a : S.LinkedAlgebra n) :
    lift k (S.oldGen n) u (1 ⊗ₜ a) = 1 ⊗ₜ (lift k (S.gen n) u * a) := by
  induction u using FreeAlgebra.induction generalizing a with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  | grade1 j =>
    rw [lift_ι_apply, lift_ι_apply, oldGen]
    split_ifs with h
    · exact S.oldOp_one_tmul n j a
    · simp [(S.isRealisation n).eq_zero j (not_lt.1 h)]
  | mul x y hx hy => simp [map_mul, hx, hy, mul_assoc]
  | add x y hx hy => simp [map_add, hx, hy, add_mul, TensorProduct.tmul_add]

/-- A word in smaller generators moved past one of the component. -/
theorem lift_oldGen_mul_newOp {u : FreeAlgebra k ι} (hu : ∀ a,
    leftD D.braiding a u = 0 ∧ rightD D.braiding a u = 0) {l : ι} (hl : S.comp l = n) :
    lift k (S.oldGen n) u * S.newOp n (S.componentMk n (FreeAlgebra.ι k l)) =
      S.newOp n (S.componentMk n (FreeAlgebra.ι k l)) *
        lift k (S.oldGen n) (scaleHom (fun m => D.braiding m l) u) := by
  set N := S.newOp n (S.componentMk n (FreeAlgebra.ι k l))
  set Φ := lift k (S.oldGen n)
  refine sub_eq_zero.1 ((eq_linkPart (q := D.braiding) (Φ := Φ)
    (coef := fun a => S.stepCoef n a l) (K := fun a => S.groupOp n (D.g a * D.g l))
    (d := fun m => D.braiding m l) (e := fun _ => 1)
    (LinearMap.mulRight k N ∘ₗ Φ.toLinearMap - LinearMap.mulLeft k N ∘ₗ Φ.toLinearMap ∘ₗ
      (scaleHom fun m => D.braiding m l).toLinearMap)
    (fun x y => ?_) (fun m => ?_) (fun a m ha => ?_) (fun a m ha => ?_) u).trans
      (linkPart_eq_zero fun a _ => by simp [hu a]))
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_mul, ← Pi.one_def, scaleHom_one]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, scaleHom_ι, map_smul, Φ, lift_ι_apply,
      oldGen]
    split_ifs with hm
    · rw [oldOp_mul_newOp, add_sub_cancel_left]
    · simp [stepCoef, hm]
  · simp only [Φ, lift_ι_apply, oldGen]
    split_ifs with hm
    · obtain ⟨-, -, hlam⟩ := of_stepCoef_ne_zero ha
      rw [one_smul, mul_comm, braiding_mul_of_linked hlam m, one_smul]
    · simp
  · simp only [Φ, lift_ι_apply, oldGen, one_mul]
    split_ifs with hm
    · rw [groupOp_mul_oldOp, smul_smul]
      congr 1
      have h := S.edge m l (by omega)
      simp only [Datum.braiding, map_mul, Units.val_mul] at h ⊢
      linear_combination (D.χ m (D.g a) : k) * h
    · simp

/-- The relations of smaller components hold for the smaller generators. -/
theorem lift_oldGen_rel {u : FreeAlgebra k ι} (hu : u ∈ S.rel) : lift k (S.oldGen n) u = 0 := by
  refine ext_stepSpace (fun a => ?_) fun l m hm => ?_
  · simp [lift_oldGen_one_tmul, (S.isRealisation n).rel u hu]
  · by_cases hl : S.comp l = n
    · obtain ⟨r, hr⟩ := S.rel_scale u hu fun m => D.braiding m l
      have h := S.lift_oldGen_mul_newOp n (fun a => ⟨S.rel_leftD u hu a, S.rel_rightD u hu a⟩) hl
      rw [hr, map_smul, mul_smul_comm] at h
      have := LinearMap.congr_fun h m
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.zero_apply] at this hm ⊢
      rw [this, hm, map_zero, smul_zero]
    · simp [S.componentMk_ι n hl]

/-- The linking relations of smaller components hold for the smaller generators. -/
theorem oldOp_link (i j : ι) (hij : S.comp i < S.comp j) (hj : S.comp j < n) :
    S.oldOp n i * S.oldOp n j - D.braiding i j • (S.oldOp n j * S.oldOp n i) =
      S.lam i j • (1 - S.groupOp n (D.g i * D.g j)) := by
  set u := FreeAlgebra.ι k i * FreeAlgebra.ι k j -
    D.braiding i j • (FreeAlgebra.ι k j * FreeAlgebra.ι k i) with hu
  have hΦ : lift k (S.oldGen n) u =
      S.oldOp n i * S.oldOp n j - D.braiding i j • (S.oldOp n j * S.oldOp n i) := by
    simp [hu, oldGen, hij.trans hj, hj]
  have hedge := S.edge i j hij.ne
  have hne : i ≠ j := fun h => hij.ne (congrArg S.comp h)
  have hD : ∀ a, leftD D.braiding a u = 0 ∧ rightD D.braiding a u = 0 := by
    intro a
    rcases eq_or_ne i a with rfl | hia
    · simp [hu, leftD_mul, rightD_mul, hne.symm, smul_smul, hedge]
    rcases eq_or_ne j a with rfl | hja
    · simp [hu, leftD_mul, rightD_mul, hne, smul_smul, hedge]
    · simp [hu, leftD_mul, rightD_mul, hia, hja]
  rw [← hΦ]
  refine ext_stepSpace (fun a => ?_) fun l m hm => ?_
  · have hlink := (S.isRealisation n).link i j hij hj
    simp only [lift_oldGen_one_tmul, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply, groupOp_tmul, map_one]
    rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_smul, hu]
    simp only [map_sub, map_smul, map_mul (lift k (S.gen n)), lift_ι_apply]
    rw [hlink, smul_mul_assoc, sub_mul, one_mul]
  by_cases hl : S.comp l = n
  · have hs : scaleHom (fun m => D.braiding m l) u = (D.braiding i l * D.braiding j l) • u := by
      simp only [hu, map_sub, map_smul, map_mul, scaleHom_ι, smul_mul_smul_comm, smul_sub,
        smul_smul]
      congr 2
      ring
    have h := S.lift_oldGen_mul_newOp n hD hl
    rw [hs, map_smul, mul_smul_comm] at h
    have h' := LinearMap.congr_fun h m
    have hK := LinearMap.congr_fun (S.groupOp_mul_newOp_ι n (D.g i * D.g j) l) m
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply] at h' hK hm ⊢
    rw [h', hm, hK, map_smul, map_sub]
    simp only [smul_sub, smul_smul]
    by_cases hlam : S.lam i j = 0
    · simp [hlam]
    have hq : D.braiding i l * D.braiding j l = 1 := by
      have h1 := S.edge i l (by omega)
      have h2 := S.edge j l (by omega)
      have h3 := braiding_mul_of_linked hlam l
      linear_combination -(D.braiding i l * D.braiding j l) * h3 +
        (D.braiding j l * D.braiding l j) * h1 + h2
    have hχ : (D.χ l (D.g i * D.g j) : k) = 1 := by
      rw [← hq]
      simp [Datum.braiding]
    simp only [hq, hχ, mul_one, one_mul]
  · simp [S.componentMk_ι n hl]

/-- The generators on the tensor product. -/
def stepOp (i : ι) : Module.End k (S.StepSpace n) :=
  if S.comp i < n then S.oldOp n i else S.newOp n (S.componentMk n (FreeAlgebra.ι k i))

/-- **The tensor product is a realisation up to the next level.** -/
theorem isRealisation_stepOp : S.IsRealisation (n + 1) (S.groupOp n) (S.stepOp n) where
  K_mul μ i := by
    unfold stepOp
    split_ifs
    · exact S.groupOp_mul_oldOp n μ i
    · exact S.groupOp_mul_newOp_ι n μ i
  rel u hu := by
    obtain ⟨c, hc⟩ := S.rel_comp u hu
    rw [← hc, lift_scaleHom]
    by_cases h : c = n
    · subst h
      have h' : lift k (fun i => (if S.comp i = c then (1 : k) else 0) • S.stepOp c i) =
          (S.newOp c).comp (S.componentMk c) := FreeAlgebra.hom_ext (funext fun i => by
        by_cases hi : S.comp i = c <;> simp [stepOp, hi, S.componentMk_ι c])
      rw [h', AlgHom.comp_apply, S.componentMk_rel c hu, map_zero]
    · have h' : (fun i => (if S.comp i = c then (1 : k) else 0) • S.stepOp n i) =
          fun i => (if S.comp i = c then (1 : k) else 0) • S.oldGen n i := funext fun i => by
        by_cases hi : S.comp i = c
        · unfold stepOp oldGen
          split_ifs with h₁
          · rfl
          · rw [S.componentMk_ι n (by omega), map_zero]
        · simp [hi]
      rw [h', ← lift_scaleHom, hc]
      exact S.lift_oldGen_rel n hu
  link i j hij hj := by
    have hi : S.comp i < n := by omega
    by_cases hj' : S.comp j < n
    · simp only [stepOp, hi, hj', if_true]
      exact S.oldOp_link n i j hij hj'
    · have h : S.comp j = n := by omega
      simp only [stepOp, hi, hj', if_true, if_false]
      rw [oldOp_mul_newOp, add_sub_cancel_left, stepCoef, if_pos ⟨hi, h⟩]
  eq_zero i hi := by
    rw [stepOp, if_neg (by omega), S.componentMk_ι n (by omega), map_zero]

omit [Fintype ι] in
/-- The smaller realisation inside the next one. -/
theorem isRealisation_restrict : S.IsRealisation n (S.group (n + 1))
    fun i => (if S.comp i < n then (1 : k) else 0) • S.gen (n + 1) i where
  K_mul μ i := by rw [mul_smul_comm, (S.isRealisation (n + 1)).K_mul, smul_comm, smul_mul_assoc]
  rel u hu := S.lift_smul_rel (S.isRealisation (n + 1)).rel _ hu
  link i j hij hj := by
    simp only [hij.trans hj, hj, if_true, one_smul]
    exact (S.isRealisation (n + 1)).link i j hij (by omega)
  eq_zero i hi := by simp [not_lt.2 hi]

/-- The smaller realisation mapped into the next. -/
def lowerHom : S.LinkedAlgebra n →ₐ[k] S.LinkedAlgebra (n + 1) :=
  (S.isRealisation_restrict n).toHom

/-- The component mapped into the next realisation. -/
def componentHom : S.ComponentAlgebra n →ₐ[k] S.LinkedAlgebra (n + 1) :=
  componentLift (lift k fun i => (if S.comp i = n then (1 : k) else 0) • S.gen (n + 1) i)
    (fun _ hu => S.lift_smul_rel (S.isRealisation (n + 1)).rel _ hu) fun i hi => by simp [hi]

omit [Fintype ι] in
/-- The component mapped into the next realisation, on a class. -/
theorem componentHom_mk (u : FreeAlgebra k ι) : S.componentHom n (S.componentMk n u) =
    lift k (fun i => (if S.comp i = n then (1 : k) else 0) • S.gen (n + 1) i) u :=
  componentLift_mk _ _ _ u

/-- The product map. -/
def stepMap : S.StepSpace n →ₗ[k] S.LinkedAlgebra (n + 1) :=
  LinearMap.mul' k (S.LinkedAlgebra (n + 1)) ∘ₗ
    TensorProduct.map (S.componentHom n).toLinearMap (S.lowerHom n).toLinearMap

omit [Fintype ι] in
/-- The product map on a pure tensor. -/
theorem stepMap_tmul (b : S.ComponentAlgebra n) (a : S.LinkedAlgebra n) :
    S.stepMap n (b ⊗ₜ a) = S.componentHom n b * S.lowerHom n a := rfl

omit [Fintype ι] in
/-- The product map and the component. -/
theorem stepMap_newOp (b : S.ComponentAlgebra n) (m : S.StepSpace n) :
    S.stepMap n (S.newOp n b m) = S.componentHom n b * S.stepMap n m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul b' a => simp [stepMap_tmul, mul_assoc]
  | add x y hx hy => simp [hx, hy, mul_add]

omit [Fintype ι] in
/-- The group commutes with the component in the next realisation. -/
theorem group_mul_componentHom (μ : Γ) (b : S.ComponentAlgebra n) :
    S.group (n + 1) μ * S.componentHom n b =
      S.componentHom n (S.scale n (charValues D μ) b) * S.group (n + 1) μ := by
  obtain ⟨u, rfl⟩ := S.componentMk_surjective n b
  simp only [scale_mk, componentHom_mk]
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 j =>
    simp only [scaleHom_ι, map_smul, lift_ι_apply, mul_smul_comm, smul_mul_assoc,
      (S.isRealisation (n + 1)).K_mul, charValues]
    exact smul_comm _ _ _
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

omit [Fintype ι] in
/-- The product map and the group. -/
theorem stepMap_groupOp (μ : Γ) (m : S.StepSpace n) :
    S.stepMap n (S.groupOp n μ m) = S.group (n + 1) μ * S.stepMap n m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul b a =>
    rw [groupOp_tmul, stepMap_tmul, stepMap_tmul, map_mul, ← mul_assoc, ← mul_assoc,
      group_mul_componentHom, lowerHom, IsRealisation.toHom_group]
  | add x y hx hy => simp [hx, hy, mul_add]

/-- The product map and a smaller generator. -/
theorem stepMap_oldOp {i : ι} (hi : S.comp i < n) (m : S.StepSpace n) :
    S.stepMap n (S.oldOp n i m) = S.gen (n + 1) i * S.stepMap n m := by
  suffices h : S.stepMap n ∘ₗ S.oldOp n i =
      LinearMap.mulLeft k (S.gen (n + 1) i) ∘ₗ S.stepMap n from LinearMap.congr_fun h m
  refine ext_stepSpace (fun a => ?_) fun j m hm => ?_
  · simp [oldOp_one_tmul, stepMap_tmul, lowerHom, hi]
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hm ⊢
    have hx := LinearMap.congr_fun (S.oldOp_mul_newOp n i j) m
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.one_apply] at hx
    rw [hx, map_add, map_smul, map_smul, map_sub, stepMap_newOp, stepMap_newOp, stepMap_groupOp,
      hm, componentHom_mk, lift_ι_apply]
    by_cases hj : S.comp j = n
    · have hlink := (S.isRealisation (n + 1)).link i j (by omega) (by omega)
      rw [stepCoef, if_pos hj, if_pos (And.intro hi hj), one_smul, ← mul_assoc, ← mul_assoc,
        ← one_sub_mul, ← smul_mul_assoc (S.lam i j), ← hlink, sub_mul, smul_mul_assoc,
        add_sub_cancel]
    · simp [stepCoef, hj]

/-- The realisation on the tensor product read on the right factor. -/
theorem toHom_lowerHom (a a' : S.LinkedAlgebra n) :
    (S.isRealisation_stepOp n).toHom (S.lowerHom n a) (1 ⊗ₜ a') = 1 ⊗ₜ (a * a') := by
  induction a using induction_on generalizing a' with
  | halg r => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  | hgroup μ => simp [lowerHom]
  | hgen i =>
    by_cases hi : S.comp i < n
    · simp [lowerHom, hi, stepOp, oldOp_one_tmul]
    · simp [lowerHom, (S.isRealisation n).eq_zero i (not_lt.1 hi)]
  | hmul a b ha hb => simp [map_mul, ha, hb, mul_assoc]
  | hadd a b ha hb => simp [map_add, ha, hb, add_mul, TensorProduct.tmul_add]

/-- The realisation on the tensor product read on the component. -/
theorem toHom_componentHom (b : S.ComponentAlgebra n) :
    (S.isRealisation_stepOp n).toHom (S.componentHom n b) = S.newOp n b := by
  obtain ⟨u, rfl⟩ := S.componentMk_surjective n b
  rw [componentHom_mk]
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => by_cases hj : S.comp j = n <;> simp [stepOp, hj, S.componentMk_ι n]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The product map intertwines the realisations. -/
theorem stepMap_toHom (a : S.LinkedAlgebra (n + 1)) (m : S.StepSpace n) :
    S.stepMap n ((S.isRealisation_stepOp n).toHom a m) = a * S.stepMap n m := by
  induction a using induction_on generalizing m with
  | halg r => simp [Algebra.algebraMap_eq_smul_one]
  | hgroup μ => rw [IsRealisation.toHom_group, stepMap_groupOp]
  | hgen i =>
    rw [IsRealisation.toHom_gen, stepOp]
    split_ifs with hi
    · exact S.stepMap_oldOp n hi m
    · rw [stepMap_newOp, componentHom_mk, lift_ι_apply]
      by_cases h : S.comp i = n
      · rw [if_pos h, one_smul]
      · rw [if_neg h, zero_smul, (S.isRealisation (n + 1)).eq_zero i (by omega)]
  | hmul a b ha hb => simp [map_mul, ha, hb, mul_assoc]
  | hadd a b ha hb => simp [map_add, ha, hb, add_mul]

/-- **The decomposition over one component.** -/
def stepEquiv : S.StepSpace n ≃ₗ[k] S.LinkedAlgebra (n + 1) :=
  LinearEquiv.ofLinearMap (S.stepMap n)
    (LinearMap.applyₗ (1 ⊗ₜ 1 : S.StepSpace n) ∘ₗ (S.isRealisation_stepOp n).toHom.toLinearMap)
    (LinearMap.ext fun a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
        LinearMap.id_apply, stepMap_toHom, stepMap_tmul, map_one, mul_one])
    (TensorProduct.ext' fun b a => by
      simp [stepMap_tmul, toHom_lowerHom, toHom_componentHom])

/-- The decomposition on a pure tensor. -/
theorem stepEquiv_tmul (b : S.ComponentAlgebra n) (a : S.LinkedAlgebra n) :
    S.stepEquiv n (b ⊗ₜ a) = S.componentHom n b * S.lowerHom n a := rfl

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
