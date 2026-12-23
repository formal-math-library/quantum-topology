import Canon.Lemmas.FurtherTheory.KRSSInvariance.CrossingClasses
import Canon.Lemmas.Soergel.ExtendTensor
import Canon.Lemmas.Soergel.RightFreeTensor
import Canon.Lemmas.Soergel.TensorTwist

/-!
# The second Markov move at a block

Let `A` and `M` be complexes over `n` variables with `A` free on the right, `r ≤ n`, and let `σ`
be a crossing of an old strand with a new last one. The reduced block homology of
`A[y] ⊗ (F(σ) ⊗ M[y])` at the block of the first `r` variables is that of `A ⊗ M`, shifted, in
every Hochschild degree.

## Main results

* `FurtherTheory.nonempty_reducedBlockHomology_tensor_Fp_extend`: a positive crossing.
* `FurtherTheory.nonempty_reducedBlockHomology_tensor_Fm_extend`: a negative crossing.
-/

open TensorProduct

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex KnotsQuivers FoamCat

variable {k : Type} [CommRing k] {n : ℕ}

section Natural

variable {W : Type} [AddCommGroup W] [Module k W] {A N N' : BimoduleComplex k n}
  (e : A.carrier ≃ₗ[k] ((Fin n →₀ ℕ) →₀ W))
  (he : ∀ q x, e (A.xr q x) = Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) (e x))

/-- The comparison `A ⊗ N ≅ W ⊗ N` is natural for maps that commute with the left actions. -/
theorem rightFreeTensorEquiv_tensorMap (h : N.carrier →ₗ[k] N'.carrier)
    (hh : ∀ i x, h (N.xl i x) = N'.xl i (h x)) (t : (A.tensor N).carrier) :
    rightFreeTensorEquiv A N' e he
        (BimoduleComplex.tensorMap LinearMap.id h (fun _ _ => rfl) hh t) =
      LinearMap.lTensor W h (rightFreeTensorEquiv A N e he t) := by
  induction t using tensor_induction with
  | tmul a x =>
    rw [tensorMap_tmul]
    show rightFreeTensorAux N' (e a) (h x) = LinearMap.lTensor W h (rightFreeTensorAux N (e a) x)
    induction e a using Finsupp.induction_linear with
    | zero => simp
    | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']
    | single α w =>
      rw [rightFreeTensorAux_single, rightFreeTensorAux_single, LinearMap.lTensor_tmul,
        comp_lact N N' h hh]
  | add t t' ht ht' => simp only [map_add, ht, ht']

end Natural

section Exact

variable {A N N' N'' : BimoduleComplex k n} (hA : A.RightFree) {f : N.carrier →ₗ[k] N'.carrier}
  (hf : ∀ i x, f (N.xl i x) = N'.xl i (f x)) {g : N''.carrier →ₗ[k] N.carrier}
  (hg : ∀ i x, g (N''.xl i x) = N.xl i (g x))

include hA in
/-- A free left factor keeps a split surjection surjective. -/
theorem surjective_tensorMap_id (s : N'.carrier →ₗ[k] N.carrier) (hs : ∀ x, f (s x) = x) :
    Function.Surjective (BimoduleComplex.tensorMap (LinearMap.id : A.carrier →ₗ[k] A.carrier) f
      (fun _ _ => rfl) hf) := by
  obtain ⟨W, _, _, e, he⟩ := hA
  intro t
  refine ⟨(rightFreeTensorEquiv A N e he).symm
    (LinearMap.lTensor W s (rightFreeTensorEquiv A N' e he t)), ?_⟩
  apply (rightFreeTensorEquiv A N' e he).injective
  rw [rightFreeTensorEquiv_tensorMap, LinearEquiv.apply_symm_apply, ← LinearMap.lTensor_comp_apply,
    show f ∘ₗ s = LinearMap.id from LinearMap.ext hs, LinearMap.lTensor_id, LinearMap.id_apply]

include hA in
/-- A free left factor keeps a split exact pair exact. -/
theorem exists_tensorMap_id_eq (s : N'.carrier →ₗ[k] N.carrier) (h : N.carrier →ₗ[k] N''.carrier)
    (hsplit : ∀ x, s (f x) + g (h x) = x) {t : (A.tensor N).carrier}
    (ht : BimoduleComplex.tensorMap (LinearMap.id : A.carrier →ₗ[k] A.carrier) f
      (fun _ _ => rfl) hf t = 0) :
    ∃ c, BimoduleComplex.tensorMap (LinearMap.id : A.carrier →ₗ[k] A.carrier) g
      (fun _ _ => rfl) hg c = t := by
  obtain ⟨W, _, _, e, he⟩ := hA
  refine ⟨(rightFreeTensorEquiv A N'' e he).symm
    (LinearMap.lTensor W h (rightFreeTensorEquiv A N e he t)), ?_⟩
  apply (rightFreeTensorEquiv A N e he).injective
  rw [rightFreeTensorEquiv_tensorMap, LinearEquiv.apply_symm_apply, ← LinearMap.lTensor_comp_apply]
  have h0 := congrArg (rightFreeTensorEquiv A N' e he) ht
  rw [rightFreeTensorEquiv_tensorMap, map_zero] at h0
  have key : LinearMap.lTensor W s ∘ₗ LinearMap.lTensor W f + LinearMap.lTensor W (g ∘ₗ h) =
      LinearMap.id := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_add,
      show s ∘ₗ f + g ∘ₗ h = LinearMap.id from LinearMap.ext hsplit, LinearMap.lTensor_id]
  have := LinearMap.congr_fun key (rightFreeTensorEquiv A N e he t)
  rwa [LinearMap.add_apply, LinearMap.comp_apply, h0, map_zero, zero_add] at this

end Exact

section ShiftedTwist

variable {U : BimoduleComplex k (n + 1)} {Q : BimoduleComplex k n}
  {f : U.carrier →ₗ[k] Q.extend.carrier} {g : Q.extend.carrier →ₗ[k] U.carrier}
  {A : Module.End k Q.carrier} (h : IsLastCrossing U Q f g A) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)

include h hr1 hr

/-- A positive crossing with the last variable whose twisting map is `f` followed by the shift. -/
theorem IsLastCrossing.nonempty_equiv_shift_pos (φ : TwistMap U (Q.extend.shift (-1) 1))
    (hφ : φ.toFun = (unshift Q.extend (-1) 1).symm.toLinearMap ∘ₗ f) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist U (Q.extend.shift (-1) 1) φ) r a j b ≃ₗ[k]
      ReducedBlockHomology Q r (a + 1) j (b - 1)) := by
  have h' : IsLastCrossing U Q φ.toFun g A := by
    rw [hφ]
    exact h
  obtain ⟨e⟩ := IsLastCrossing.nonempty_equiv_pos φ h' hr1 hr a j b
  rw [sub_neg_eq_add] at e
  exact ⟨e⟩

/-- A negative crossing with the last variable whose twisting map is the shift followed by
`g`. -/
theorem IsLastCrossing.nonempty_equiv_shift_neg (φ : TwistMap (Q.extend.shift 1 (-1)) U)
    (hφ : φ.toFun = g ∘ₗ (unshift Q.extend 1 (-1)).toLinearMap)
    (hf : IsBimodHom U Q.extend 1 0 f) (hfd : ∀ u, f (U.d u) = Q.extend.d (f u)) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist (Q.extend.shift 1 (-1)) U φ) r a j b ≃ₗ[k]
      ReducedBlockHomology Q r (a + 3) (j - 1) b) := by
  let f' := (unshift Q.extend 1 (-1)).symm.toLinearMap ∘ₗ f
  have h' : IsLastCrossing U Q f' φ.toFun A := by
    rw [hφ]
    exact h
  obtain ⟨e⟩ := IsLastCrossing.nonempty_equiv_neg φ h' (c := 2) (e := -1)
    (((isBimodHom_unshift_symm Q.extend 1 (-1)).comp hf).congr_deg (by ring) (by ring))
    (fun u => by
      apply (unshift Q.extend 1 (-1)).injective
      simp [f', unshift_d, hfd]) hr1 hr a j b
  rw [show a + (2 - 1 + 2) = a + 3 by ring, show j + -1 = j - 1 by ring,
    show b + (-1 - -1) = b by ring] at e
  exact ⟨e⟩

end ShiftedTwist

section Crossing

variable (A M : BimoduleComplex k n) (x : Fin n)

/-- The middle term of a crossing of the strand `x` with the new last one. -/
abbrev middleTerm : BimoduleComplex k (n + 1) :=
  A.extend.tensor (Bfun x.castSucc (Fin.last n) M.extend)

/-- The multiplication of the middle term of a crossing on coefficients. -/
def mergeCoeff : (Bfun x.castSucc (Fin.last n) M.extend).carrier →ₗ[k] M.extend.carrier :=
  (unshift M.extend (-1) 1).toLinearMap ∘ₗ (fpMap x.castSucc (Fin.last n) M.extend).toFun

/-- The multiplication on coefficients is a map of bimodules of degree `(1, 0)`. -/
theorem isBimodHom_mergeCoeff :
    IsBimodHom (Bfun x.castSucc (Fin.last n) M.extend) M.extend 1 0 (mergeCoeff M x) :=
  ((isBimodHom_unshift M.extend (-1) 1).comp
    (fpMap x.castSucc (Fin.last n) M.extend).isBimodHom).congr_deg (by ring) (by ring)

/-- The map into the middle term of a crossing on coefficients. -/
def splitCoeff : M.extend.carrier →ₗ[k] (Bfun x.castSucc (Fin.last n) M.extend).carrier :=
  (fmMap x.castSucc (Fin.last n) M.extend).toFun ∘ₗ (unshift M.extend 1 (-1)).symm.toLinearMap

/-- The map into the middle term on coefficients is a map of bimodules of degree `(1, 0)`. -/
theorem isBimodHom_splitCoeff :
    IsBimodHom M.extend (Bfun x.castSucc (Fin.last n) M.extend) 1 0 (splitCoeff M x) :=
  ((fmMap x.castSucc (Fin.last n) M.extend).isBimodHom.comp
    (isBimodHom_unshift_symm M.extend 1 (-1))).congr_deg (by ring) (by ring)

/-- The formula for the multiplication on coefficients. -/
theorem mergeCoeff_apply (u : (Bfun x.castSucc (Fin.last n) M.extend).carrier) :
    mergeCoeff M x u = Bfun.fst u + M.extend.xl x.castSucc (Bfun.snd u) :=
  rfl

/-- The first coordinate of the map into the middle term. -/
theorem fst_splitCoeff (z : M.extend.carrier) :
    Bfun.fst (splitCoeff M x z) = -M.extend.xl (Fin.last n) z := by
  show -M.extend.xl (Fin.last n) z + 0 = _
  rw [add_zero]

/-- The second coordinate of the map into the middle term. -/
theorem snd_splitCoeff (z : M.extend.carrier) : Bfun.snd (splitCoeff M x z) = z := by
  show -(0 : M.extend.carrier) + z = _
  rw [neg_zero, zero_add]

/-- The multiplication on coefficients commutes with the differentials. -/
theorem mergeCoeff_d (u : (Bfun x.castSucc (Fin.last n) M.extend).carrier) :
    mergeCoeff M x ((Bfun x.castSucc (Fin.last n) M.extend).d u) =
      M.extend.d (mergeCoeff M x u) := by
  rw [mergeCoeff_apply, mergeCoeff_apply, Bfun.fst_d, Bfun.snd_d, map_add, M.extend.d_xl_apply]

/-- The map into the middle term on coefficients commutes with the differentials. -/
theorem splitCoeff_d (z : M.extend.carrier) :
    splitCoeff M x (M.extend.d z) =
      (Bfun x.castSucc (Fin.last n) M.extend).d (splitCoeff M x z) := by
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_d, fst_splitCoeff, fst_splitCoeff, map_neg, M.extend.d_xl_apply]
  · rw [Bfun.snd_d, snd_splitCoeff, snd_splitCoeff]

/-- The identification of `(A ⊗ M)[y]` with `A[y] ⊗ M[y]`, backwards. -/
abbrev joinExtend :
    (A.extend.tensor M.extend).carrier ≃ₗ[k] (A.tensor M).extend.carrier :=
  (extendTensorEquiv A M).symm

/-- The identification of `(A ⊗ M)[y]` with `A[y] ⊗ M[y]` respects bimodules and degrees. -/
theorem isBimodHom_joinExtend :
    IsBimodHom (A.extend.tensor M.extend) (A.tensor M).extend 0 0 (joinExtend A M).toLinearMap :=
  IsBimodHom.symm _ (extendTensorEquiv_isBimodHom A M)

/-- The identification commutes with the differentials. -/
theorem joinExtend_d (t : (A.extend.tensor M.extend).carrier) :
    joinExtend A M ((A.extend.tensor M.extend).d t) =
      (A.tensor M).extend.d (joinExtend A M t) := by
  apply (extendTensorEquiv A M).injective
  rw [LinearEquiv.apply_symm_apply, extendTensorEquiv_d, LinearEquiv.apply_symm_apply]

/-- The multiplication of the middle term of a crossing. -/
def mergeHom : (middleTerm A M x).carrier →ₗ[k] (A.tensor M).extend.carrier :=
  (joinExtend A M).toLinearMap ∘ₗ
    BimoduleComplex.tensorMap LinearMap.id (mergeCoeff M x) (fun _ _ => rfl)
      (isBimodHom_mergeCoeff M x).xl

/-- The map into the middle term of a crossing. -/
def splitHom : (A.tensor M).extend.carrier →ₗ[k] (middleTerm A M x).carrier :=
  BimoduleComplex.tensorMap LinearMap.id (splitCoeff M x) (fun _ _ => rfl)
      (isBimodHom_splitCoeff M x).xl ∘ₗ
    (extendTensorEquiv A M).toLinearMap

/-- The multiplication of the middle term is a map of bimodules of degree `(1, 0)`. -/
theorem isBimodHom_mergeHom :
    IsBimodHom (middleTerm A M x) (A.tensor M).extend 1 0 (mergeHom A M x) :=
  ((isBimodHom_joinExtend A M).comp
    ((IsBimodHom.id A.extend).tensorMap (isBimodHom_mergeCoeff M x))).congr_deg (by ring) (by ring)

/-- The map into the middle term is a map of bimodules of degree `(1, 0)`. -/
theorem isBimodHom_splitHom :
    IsBimodHom (A.tensor M).extend (middleTerm A M x) 1 0 (splitHom A M x) :=
  (((IsBimodHom.id A.extend).tensorMap (isBimodHom_splitCoeff M x)).comp
    (extendTensorEquiv_isBimodHom A M)).congr_deg (by ring) (by ring)

/-- The multiplication of the middle term commutes with the differentials. -/
theorem mergeHom_d (t : (middleTerm A M x).carrier) :
    mergeHom A M x ((middleTerm A M x).d t) = (A.tensor M).extend.d (mergeHom A M x t) := by
  simp only [mergeHom, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← joinExtend_d]
  refine congrArg _ ?_
  induction t using tensor_induction with
  | tmul a u => simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_apply, mergeCoeff_d]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The map into the middle term commutes with the differentials. -/
theorem splitHom_d (z : (A.tensor M).extend.carrier) :
    splitHom A M x ((A.tensor M).extend.d z) = (middleTerm A M x).d (splitHom A M x z) := by
  simp only [splitHom, LinearMap.comp_apply, LinearEquiv.coe_coe, extendTensorEquiv_d]
  generalize extendTensorEquiv A M z = t
  induction t using tensor_induction with
  | tmul a u => simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_apply, splitCoeff_d]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The left multiplication by `x` of the right factor, on `A ⊗ M`. -/
def middleMul : Module.End k (A.tensor M).carrier :=
  BimoduleComplex.tensorMap LinearMap.id (M.xl x) (fun _ _ => rfl)
    fun i m => M.xl_comm_apply x i m

/-- The middle multiplication is a map of bimodules of degree `(2, 0)`. -/
theorem isBimodHom_middleMul :
    IsBimodHom (A.tensor M) (A.tensor M) 2 0 (middleMul A M x) :=
  ((IsBimodHom.id A).tensorMap
    (⟨fun i m => M.xl_comm_apply x i m, fun i m => M.xl_xr_comm_apply x i m,
      fun p q m hm => by rw [add_zero]; exact M.xl_mem x p q m hm⟩ :
      IsBimodHom M M 2 0 (M.xl x))).congr_deg (by ring) (by ring)

/-- The left multiplication by `x` of the right factor, on `(A ⊗ M)[y]`. -/
abbrev middleExt : Module.End k (A.tensor M).extend.carrier :=
  Finsupp.mapRange.linearMap (middleMul A M x)

/-- The middle multiplication on `A[y] ⊗ M[y]` is the left action of the old variable on `M[y]`. -/
theorem extendTensorEquiv_middleMul (z : (A.tensor M).extend.carrier) :
    extendTensorEquiv A M (middleExt A M x z) =
      BimoduleComplex.tensorMap LinearMap.id (M.extend.xl x.castSucc) (fun _ _ => rfl)
        (fun i m => M.extend.xl_comm_apply x.castSucc i m) (extendTensorEquiv A M z) := by
  refine LinearMap.congr_fun
    (f := (extendTensorEquiv A M).toLinearMap ∘ₗ middleExt A M x)
    (g := BimoduleComplex.tensorMap LinearMap.id (M.extend.xl x.castSucc) (fun _ _ => rfl)
        (fun i m => M.extend.xl_comm_apply x.castSucc i m) ∘ₗ
      (extendTensorEquiv A M).toLinearMap) (tensor_extend_hom_ext A M fun j a m => ?_) z
  have h : middleExt A M x ((A.tensor M).extendSingle j (tmul A M a m)) =
      (A.tensor M).extendSingle j (middleMul A M x (tmul A M a m)) :=
    Finsupp.mapRange_single (hf := map_zero _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h, middleMul,
    tensorMap_tmul, extendTensorEquiv_single, extendTensorEquiv_single, tensorMap_tmul,
    LinearMap.id_apply, LinearMap.id_apply, extend_xl_castSucc_single]

/-- The composite of the two maps is the middle multiplication less the new variable. -/
theorem mergeHom_splitHom (z : (A.tensor M).extend.carrier) :
    mergeHom A M x (splitHom A M x z) =
      middleExt A M x z - (A.tensor M).extend.xl (Fin.last n) z := by
  apply (extendTensorEquiv A M).injective
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  rw [map_sub, extendTensorEquiv_middleMul,
    show extendTensorEquiv A M ((A.tensor M).extend.xl (Fin.last n) z) =
      (A.extend.tensor M.extend).xl (Fin.last n) (extendTensorEquiv A M z) from
        (extendTensorEquiv_isBimodHom A M).xl (Fin.last n) z]
  simp only [splitHom, LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize extendTensorEquiv A M z = t
  induction t using tensor_induction with
  | tmul a u =>
    simp only [tensorMap_tmul, LinearMap.id_apply, tensor_xl_tmul]
    rw [A.extend_xl_last_eq_xr_last, xr_tmul, mergeCoeff_apply, fst_splitCoeff, snd_splitCoeff,
      ← BimoduleComplex.tmul_sub, neg_add_eq_sub]
  | add t t' ht ht' => simp only [map_add, ht, ht', add_sub_add_comm]

/-- The composite of the two maps of a crossing, with the sign of a `IsLastCrossing`. -/
theorem neg_mergeHom_splitHom (z : ℕ →₀ (A.tensor M).carrier) :
    -mergeHom A M x (splitHom A M x z) =
      mulVar (k := k) (A.tensor M).carrier z -
        Finsupp.mapRange.linearMap (middleMul A M x) z :=
  (congrArg Neg.neg (mergeHom_splitHom A M x z)).trans ((neg_sub _ _).trans
    (congrArg (fun v : (A.tensor M).extend.carrier => v - middleExt A M x z)
      (LinearMap.congr_fun (extend_xl_last (A.tensor M)) z)))

/-- The operator of the new variable on the middle term. -/
theorem middleTerm_theta_last (t : (middleTerm A M x).carrier) :
    (middleTerm A M x).theta (Fin.last n) t =
      BimoduleComplex.tensorMap LinearMap.id
        ((Bfun x.castSucc (Fin.last n) M.extend).theta (Fin.last n)) (fun _ _ => rfl)
        (fun i u => (biHom_theta
          (⟨fun j v => (Bfun x.castSucc (Fin.last n) M.extend).xl_comm_apply i j v,
            fun j v => (Bfun x.castSucc (Fin.last n) M.extend).xl_xr_comm_apply i j v⟩ :
            (Bfun x.castSucc (Fin.last n) M.extend).xl i ∈ biHom _ _) _ u).symm) t := by
  induction t using tensor_induction with
  | tmul a u =>
    rw [theta_apply, tensor_xl_tmul, tensor_xr_tmul, A.extend_xl_last_eq_xr_last, xr_tmul,
      tensorMap_tmul, LinearMap.id_apply, theta_apply, BimoduleComplex.tmul_sub]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The first coordinate of the operator of the new variable on the middle coefficients. -/
theorem fst_bfun_theta_last (u : (Bfun x.castSucc (Fin.last n) M.extend).carrier) :
    Bfun.fst ((Bfun x.castSucc (Fin.last n) M.extend).theta (Fin.last n) u) =
      M.extend.xl x.castSucc (Bfun.fst u + M.extend.xl (Fin.last n) (Bfun.snd u)) := by
  rw [theta_apply, map_sub, Bfun.fst_xl, Bfun.fst_xr, eps_right (Fin.castSucc_ne_last x),
    M.extend_xl_last_eq_xr_last, map_add, neg_smul, one_smul]
  abel

/-- The second coordinate of the operator of the new variable on the middle coefficients. -/
theorem snd_bfun_theta_last (u : (Bfun x.castSucc (Fin.last n) M.extend).carrier) :
    Bfun.snd ((Bfun x.castSucc (Fin.last n) M.extend).theta (Fin.last n) u) =
      -(Bfun.fst u + M.extend.xl (Fin.last n) (Bfun.snd u)) := by
  rw [theta_apply, map_sub, Bfun.snd_xl, Bfun.snd_xr, eps_right (Fin.castSucc_ne_last x),
    M.extend_xl_last_eq_xr_last, neg_smul, one_smul]
  abel

variable {A} (hA : A.RightFree)

include hA in
/-- The multiplication of the middle term is surjective for `A` free on the right. -/
theorem surjective_mergeHom : Function.Surjective (mergeHom A M x) :=
  (joinExtend A M).surjective.comp (surjective_tensorMap_id hA.extend _
    Bfun.inl fun u => by
      rw [mergeCoeff_apply, Bfun.fst_inl, Bfun.snd_inl, map_zero, add_zero])

include hA in
/-- The kernel of the multiplication consists of values of the operator of the new variable. -/
theorem exists_theta_eq_of_mergeHom {t : (middleTerm A M x).carrier}
    (ht : mergeHom A M x t = 0) : ∃ c, (middleTerm A M x).theta (Fin.last n) c = t := by
  obtain ⟨c, hc⟩ := exists_tensorMap_id_eq hA.extend (isBimodHom_mergeCoeff M x).xl
    (g := (Bfun x.castSucc (Fin.last n) M.extend).theta (Fin.last n))
    (fun i u => (biHom_theta
      (⟨fun j v => (Bfun x.castSucc (Fin.last n) M.extend).xl_comm_apply i j v,
        fun j v => (Bfun x.castSucc (Fin.last n) M.extend).xl_xr_comm_apply i j v⟩ :
        (Bfun x.castSucc (Fin.last n) M.extend).xl i ∈ biHom _ _) _ u).symm)
    Bfun.inl (-(Bfun.inl ∘ₗ Bfun.snd)) (fun u => by
      refine Bfun.ext ?_ ?_
      · simp only [map_add, Bfun.fst_inl, fst_bfun_theta_last, LinearMap.neg_apply,
          LinearMap.comp_apply, map_neg, Bfun.snd_inl, map_zero, mergeCoeff_apply]
        abel
      · simp only [map_add, Bfun.snd_inl, snd_bfun_theta_last, LinearMap.neg_apply,
          LinearMap.comp_apply, map_neg, Bfun.fst_inl, map_zero, zero_add, add_zero,
          neg_neg]) ((joinExtend A M).map_eq_zero_iff.mp ht)
  exact ⟨c, (middleTerm_theta_last A M x c).trans hc⟩

include hA in
/-- The kernel of the operator of the new variable consists of values of the map into the middle
term. -/
theorem exists_splitHom_eq {t : (middleTerm A M x).carrier}
    (ht : (middleTerm A M x).theta (Fin.last n) t = 0) : ∃ z, splitHom A M x z = t := by
  rw [middleTerm_theta_last] at ht
  obtain ⟨c, hc⟩ := exists_tensorMap_id_eq hA.extend _ (isBimodHom_splitCoeff M x).xl
    (-(Bfun.inl ∘ₗ Bfun.snd)) Bfun.snd (fun u => by
      refine Bfun.ext ?_ ?_
      · simp only [map_add, LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Bfun.fst_inl,
          snd_bfun_theta_last, fst_splitCoeff, neg_neg]
        abel
      · simp only [map_add, LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Bfun.snd_inl,
          snd_splitCoeff, neg_zero, zero_add]) ht
  exact ⟨(extendTensorEquiv A M).symm c, by
    rw [splitHom, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hc⟩

include hA in
/-- The middle term of a crossing, for the positive one. -/
theorem isLastCrossing_pos :
    IsLastCrossing (middleTerm A M x) (A.tensor M) (mergeHom A M x) (-splitHom A M x)
      (middleMul A M x) where
  f_mem := (isBimodHom_mergeHom A M x).mem_biHom
  g_mem := neg_mem (isBimodHom_splitHom A M x).mem_biHom
  A_mem := mem_biCentralizer_of_mem_biHom (isBimodHom_middleMul A M x).mem_biHom
  A_piece a b v hv := by simpa using (isBimodHom_middleMul A M x).mem a b v hv
  A_d v := by
    induction v using tensor_induction with
    | tmul a m => simp [middleMul, tensor_d_tmul, M.d_xl_apply]
    | add v w hv hw => simp only [map_add, hv, hw]
  surjective_f := surjective_mergeHom M x hA
  exists_theta_eq _ hu := exists_theta_eq_of_mergeHom M x hA hu
  exists_g_eq u hu := by
    obtain ⟨z, hz⟩ := exists_splitHom_eq M x hA hu
    exact ⟨-z, ((LinearMap.neg_apply _ _).trans (congrArg Neg.neg (map_neg _ z))).trans
      ((neg_neg _).trans hz)⟩
  f_g z := (map_neg (mergeHom A M x) _).trans (neg_mergeHom_splitHom A M x z)

include hA in
/-- The middle term of a crossing, for the negative one. -/
theorem isLastCrossing_neg :
    IsLastCrossing (middleTerm A M x) (A.tensor M) (-mergeHom A M x) (splitHom A M x)
      (middleMul A M x) :=
  let h := isLastCrossing_pos M x hA
  { f_mem := neg_mem h.f_mem
    g_mem := (isBimodHom_splitHom A M x).mem_biHom
    A_mem := h.A_mem
    A_piece := h.A_piece
    A_d := h.A_d
    surjective_f := fun q => (surjective_mergeHom M x hA (-q)).imp fun u hu => by
      rw [LinearMap.neg_apply, hu, neg_neg]
    exists_theta_eq := fun u hu => exists_theta_eq_of_mergeHom M x hA (neg_eq_zero.mp hu)
    exists_g_eq := fun u hu => exists_splitHom_eq M x hA hu
    f_g := neg_mergeHom_splitHom A M x }

variable (A)

/-- The twisting map of a positive crossing. -/
def mergeTwist : TwistMap (middleTerm A M x) ((A.tensor M).extend.shift (-1) 1) where
  toFun := (unshift (A.tensor M).extend (-1) 1).symm.toLinearMap ∘ₗ mergeHom A M x
  isBimodHom := ((isBimodHom_unshift_symm (A.tensor M).extend (-1) 1).comp
    (isBimodHom_mergeHom A M x)).congr_deg (by ring) (by ring)
  anti u := by
    apply (unshift (A.tensor M).extend (-1) 1).injective
    simp [unshift_d, mergeHom_d]

/-- The twisting map of a negative crossing. -/
def splitTwist : TwistMap ((A.tensor M).extend.shift 1 (-1)) (middleTerm A M x) where
  toFun := splitHom A M x ∘ₗ (unshift (A.tensor M).extend 1 (-1)).toLinearMap
  isBimodHom := ((isBimodHom_splitHom A M x).comp
    (isBimodHom_unshift (A.tensor M).extend 1 (-1))).congr_deg (by ring) (by ring)
  anti u := by
    simp [unshift_d, splitHom_d]

/-- The crossing in the middle as a twisted direct sum. -/
theorem htpyEquiv_tensor_Fp_extend :
    HtpyEquiv (A.extend.tensor (Fp x.castSucc (Fin.last n) M.extend))
      (twist (middleTerm A M x) ((A.tensor M).extend.shift (-1) 1) (mergeTwist A M x)) := by
  refine (HtpyEquiv.tensor_twist A.extend _).trans ?_
  let ψ := (fpMap x.castSucc (Fin.last n) M.extend).tensorLeft A.extend
  let eB := (tensorShiftEquiv A.extend M.extend (-1) 1).trans (shiftEquiv (joinExtend A M) (-1) 1)
  refine ⟨HtpyData.coneTwist ψ.toFun ((isBimodHom_zero_iff_isHom 1 _).1 ψ.isBimodHom)
    (LinearMap.ext fun m => (add_comm _ _).trans (ψ.anti m)) (mergeTwist A M x)
    (LinearEquiv.refl k _) eB (IsBimodHom.id _)
    (((shiftEquiv_isBimodHom _ _ (joinExtend A M) (isBimodHom_joinExtend A M)).comp
      (tensorShiftEquiv_isBimodHom A.extend M.extend (-1) 1)).congr_deg (add_zero 0) (add_zero 0))
    (fun _ => rfl) (fun m => ?_) fun t => ?_⟩
  · show shiftEquiv (joinExtend A M) (-1) 1 (tensorShiftEquiv A.extend M.extend (-1) 1 _) = _
    rw [tensorShiftEquiv_d, shiftEquiv_d _ _ _ (joinExtend_d A M)]
    rfl
  · apply (unshift (A.tensor M).extend (-1) 1).injective
    show mergeHom A M x t = joinExtend A M
      (unshift _ (-1) 1 (tensorShiftEquiv A.extend M.extend (-1) 1 (ψ.toFun t)))
    refine congrArg (joinExtend A M) ?_
    induction t using tensor_induction with
    | tmul a u =>
      rw [TwistMap.tensorLeft_tmul, unshift_tensorShiftEquiv_tmul, tensorMap_tmul,
        signPow, if_neg (by decide), A.extend.sign_sign_apply]
      rfl
    | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The crossing in the middle as a twisted direct sum. -/
theorem htpyEquiv_tensor_Fm_extend :
    HtpyEquiv (A.extend.tensor (Fm x.castSucc (Fin.last n) M.extend))
      (twist ((A.tensor M).extend.shift 1 (-1)) (middleTerm A M x) (splitTwist A M x)) := by
  refine (HtpyEquiv.tensor_twist A.extend _).trans ?_
  let ψ := (fmMap x.castSucc (Fin.last n) M.extend).tensorLeft A.extend
  let eA := (tensorShiftEquiv A.extend M.extend 1 (-1)).trans (shiftEquiv (joinExtend A M) 1 (-1))
  refine ⟨HtpyData.coneTwist ψ.toFun ((isBimodHom_zero_iff_isHom 1 _).1 ψ.isBimodHom)
    (LinearMap.ext fun m => (add_comm _ _).trans (ψ.anti m)) (splitTwist A M x)
    eA (LinearEquiv.refl k _)
    (((shiftEquiv_isBimodHom _ _ (joinExtend A M) (isBimodHom_joinExtend A M)).comp
      (tensorShiftEquiv_isBimodHom A.extend M.extend 1 (-1))).congr_deg (add_zero 0) (add_zero 0))
    (IsBimodHom.id _) (fun m => ?_) (fun _ => rfl) fun t => ?_⟩
  · show shiftEquiv (joinExtend A M) 1 (-1) (tensorShiftEquiv A.extend M.extend 1 (-1) _) = _
    rw [tensorShiftEquiv_d, shiftEquiv_d _ _ _ (joinExtend_d A M)]
    rfl
  · show BimoduleComplex.tensorMap LinearMap.id (splitCoeff M x) (fun _ _ => rfl)
        (isBimodHom_splitCoeff M x).xl (extendTensorEquiv A M (joinExtend A M
          (unshift _ 1 (-1) (tensorShiftEquiv A.extend M.extend 1 (-1) t)))) = ψ.toFun t
    rw [LinearEquiv.apply_symm_apply]
    induction t using tensor_induction with
    | tmul a u =>
      rw [TwistMap.tensorLeft_tmul, unshift_tensorShiftEquiv_tmul, tensorMap_tmul,
        signPow, if_neg (by decide), LinearMap.id_apply]
      rfl
    | add t t' ht ht' => simp only [map_add, ht, ht']

variable {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)

include hA hr1 hr in
/-- **The second Markov move at a block, positive crossing.** -/
theorem nonempty_reducedBlockHomology_tensor_Fp_extend (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (A.extend.tensor (Fp x.castSucc (Fin.last n) M.extend)) r a j b
      ≃ₗ[k] ReducedBlockHomology (A.tensor M) r (a + 1) j (b - 1)) := by
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv (htpyEquiv_tensor_Fp_extend A M x) r a j b
  obtain ⟨e₂⟩ := (isLastCrossing_pos M x hA).nonempty_equiv_shift_pos hr1 hr (mergeTwist A M x)
    rfl a j b
  exact ⟨e₁.trans e₂⟩

include hA hr1 hr in
/-- **The second Markov move at a block, negative crossing.** -/
theorem nonempty_reducedBlockHomology_tensor_Fm_extend (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (A.extend.tensor (Fm x.castSucc (Fin.last n) M.extend)) r a j b
      ≃ₗ[k] ReducedBlockHomology (A.tensor M) r (a + 3) (j - 1) b) := by
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv (htpyEquiv_tensor_Fm_extend A M x) r a j b
  obtain ⟨e₂⟩ := (isLastCrossing_neg M x hA).nonempty_equiv_shift_neg hr1 hr (splitTwist A M x)
    rfl (isBimodHom_mergeHom A M x).neg
    (fun u => by rw [LinearMap.neg_apply, LinearMap.neg_apply, mergeHom_d, map_neg]) a j b
  exact ⟨e₁.trans e₂⟩

end Crossing

end FurtherTheory
