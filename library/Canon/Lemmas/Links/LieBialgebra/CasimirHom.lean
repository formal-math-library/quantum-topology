import Canon.Published.LieBialgebra.Constraints
import Canon.Published.LieBialgebra.TensorProduct

/-!
# The constraints of the Drinfeld category are morphisms

The operator `Ω` on a tensor product of two Drinfeld–Yetter modules commutes with the action and
with the coaction. So do the terms of the series that make up the associativity constraint and the
braiding of the Drinfeld category.

## Main results

* `Published.LieBialgebra.DrinfeldYetterModule.isHom_casimir`: `Ω` is a morphism.
* `Published.LieBialgebra.DrinfeldYetterModule.isHom_assocHom`, `isHom_assocInv`, `isHom_braidHom`,
  `isHom_braidInv`: the terms of the constraints are morphisms.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

variable {R L U V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [LieRingModule L U] [LieModule R L U]
  [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] {B : LieBialgebra R L}

section Casimir

variable (V) in
/-- The map `y ⊗ v ↦ v ⊗ y · w`. -/
def actSecond (w : W) : L ⊗[R] V →ₗ[R] V ⊗[R] W :=
  (TensorProduct.comm R W V).toLinearMap ∘ₗ
    ((LieModule.toEnd R L W : L →ₗ[R] Module.End R W).flip w).rTensor V

variable (W) in
/-- The map `y ⊗ w ↦ y · v ⊗ w`. -/
def actFirst (v : V) : L ⊗[R] W →ₗ[R] V ⊗[R] W :=
  ((LieModule.toEnd R L V : L →ₗ[R] Module.End R V).flip v).rTensor W

omit [LieRingModule L V] [LieModule R L V] in
theorem actSecond_tmul (w : W) (y : L) (v : V) :
    actSecond V w (y ⊗ₜ[R] v) = v ⊗ₜ ⁅y, w⁆ := by
  simp [actSecond]

omit [LieRingModule L W] [LieModule R L W] in
theorem actFirst_tmul (v : V) (y : L) (w : W) :
    actFirst W v (y ⊗ₜ[R] w) = ⁅y, v⁆ ⊗ₜ w := by
  simp [actFirst]

variable (R L V W) in
/-- The map `(y ⊗ v) ⊗ (z ⊗ w) ↦ [y, z] ⊗ (v ⊗ w)`. -/
def bracketMiddle : (L ⊗[R] V) ⊗[R] (L ⊗[R] W) →ₗ[R] L ⊗[R] (V ⊗[R] W) :=
  (actionMap R L L).rTensor (V ⊗[R] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L V L W).toLinearMap

variable (R L V W) in
/-- The map `(y ⊗ v) ⊗ (z ⊗ w) ↦ y ⊗ (z · v ⊗ w)`. -/
def actFirstMiddle : (L ⊗[R] V) ⊗[R] (L ⊗[R] W) →ₗ[R] L ⊗[R] (V ⊗[R] W) :=
  ((actionMap R L V).rTensor W ∘ₗ (TensorProduct.assoc R L V W).symm.toLinearMap ∘ₗ
    (TensorProduct.leftComm R V L W).toLinearMap).lTensor L ∘ₗ
      (TensorProduct.assoc R L V (L ⊗[R] W)).toLinearMap

variable (R L V W) in
/-- The map `(y ⊗ v) ⊗ (z ⊗ w) ↦ z ⊗ (v ⊗ y · w)`. -/
def actSecondMiddle : (L ⊗[R] V) ⊗[R] (L ⊗[R] W) →ₗ[R] L ⊗[R] (V ⊗[R] W) :=
  (TensorProduct.leftComm R V L W).toLinearMap ∘ₗ
    ((actionMap R L W).lTensor L ∘ₗ (TensorProduct.leftComm R L L W).toLinearMap).lTensor V ∘ₗ
      (TensorProduct.leftComm R L V (L ⊗[R] W)).toLinearMap ∘ₗ
        (TensorProduct.assoc R L V (L ⊗[R] W)).toLinearMap

omit [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] in
theorem bracketMiddle_tmul (y z : L) (v : V) (w : W) :
    bracketMiddle R L V W ((y ⊗ₜ v) ⊗ₜ (z ⊗ₜ w)) = ⁅y, z⁆ ⊗ₜ (v ⊗ₜ w) := by
  simp [bracketMiddle, actionMap]

omit [LieRingModule L W] [LieModule R L W] in
theorem actFirstMiddle_tmul (y z : L) (v : V) (w : W) :
    actFirstMiddle R L V W ((y ⊗ₜ v) ⊗ₜ (z ⊗ₜ w)) = y ⊗ₜ (⁅z, v⁆ ⊗ₜ w) := by
  simp [actFirstMiddle, actionMap]

omit [LieRingModule L V] [LieModule R L V] in
theorem actSecondMiddle_tmul (y z : L) (v : V) (w : W) :
    actSecondMiddle R L V W ((y ⊗ₜ v) ⊗ₜ (z ⊗ₜ w)) = z ⊗ₜ (v ⊗ₜ ⁅y, w⁆) := by
  simp [actSecondMiddle, actionMap]

variable (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)

/-- The operator `Ω` in terms of the two coactions. -/
theorem casimir_tmul (v : V) (w : W) :
    M.casimir N (v ⊗ₜ w) = actSecond V w (M.coaction v) + actFirst W v (N.coaction w) := by
  have h₁ (t : L ⊗[R] V) : (actionMap R L W).lTensor V (TensorProduct.leftComm R L V W
      (TensorProduct.assoc R L V W (t ⊗ₜ w))) = actSecond V w t := by
    induction t with
    | zero => simp
    | tmul y v => simp [actSecond_tmul, actionMap]
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  have h₂ (t : L ⊗[R] W) : (actionMap R L V).rTensor W ((TensorProduct.assoc R L V W).symm
      (TensorProduct.leftComm R V L W (v ⊗ₜ t))) = actFirst W v t := by
    induction t with
    | zero => simp
    | tmul y v => simp [actFirst_tmul, actionMap]
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  rw [← h₁, ← h₂]
  rfl

/-- The coaction of a tensor product, after the action of the coaction of the first factor on the
second one. -/
theorem tensorCoaction_actSecond (s : L ⊗[R] V) (w : W) :
    tensorCoaction M.coaction N.coaction (actSecond V w s) =
      (actSecond V w).lTensor L (TensorProduct.leftComm R L L V (M.coaction.lTensor L s)) -
        (actSecond V w).lTensor L (TensorProduct.assoc R L L V (B.cobracket.rTensor V s)) +
          bracketMiddle R L V W (s ⊗ₜ N.coaction w) +
            actSecondMiddle R L V W (s ⊗ₜ N.coaction w) := by
  induction s with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]; abel
  | tmul y v =>
    have h₁ (s : L ⊗[R] V) : TensorProduct.assoc R L V W (s ⊗ₜ ⁅y, w⁆) =
        (actSecond V w).lTensor L (TensorProduct.leftComm R L L V (y ⊗ₜ s)) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
      | tmul z v => simp [actSecond_tmul]
    have h₂ (t : L ⊗[R] W) : TensorProduct.leftComm R V L W (v ⊗ₜ ⁅y, t⁆) =
        bracketMiddle R L V W ((y ⊗ₜ v) ⊗ₜ t) + actSecondMiddle R L V W ((y ⊗ₜ v) ⊗ₜ t) := by
      induction t with
      | zero => simp
      | add a b ha hb => simp only [lie_add, tmul_add, map_add, ha, hb]; abel
      | tmul z w =>
        rw [TensorProduct.LieModule.lie_tmul_right, tmul_add, map_add, leftComm_tmul, leftComm_tmul,
          bracketMiddle_tmul, actSecondMiddle_tmul]
    have h₃ (d : L ⊗[R] L) : TensorProduct.leftComm R V L W
        (v ⊗ₜ (actionMap R L W).lTensor L (TensorProduct.assoc R L L W (d ⊗ₜ w))) =
          (actSecond V w).lTensor L (TensorProduct.assoc R L L V (d ⊗ₜ v)) := by
      induction d with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
      | tmul a b => simp [actSecond_tmul, actionMap]
    rw [actSecond_tmul, tensorCoaction_tmul, N.coaction_lie, tmul_sub, map_sub, h₁, h₂, h₃,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    abel

/-- The coaction of a tensor product, after the action of the coaction of the second factor on the
first one. -/
theorem tensorCoaction_actFirst (v : V) (t : L ⊗[R] W) :
    tensorCoaction M.coaction N.coaction (actFirst W v t) =
      (actFirst W v).lTensor L (TensorProduct.leftComm R L L W (N.coaction.lTensor L t)) -
        (actFirst W v).lTensor L (TensorProduct.assoc R L L W (B.cobracket.rTensor W t)) -
          bracketMiddle R L V W (M.coaction v ⊗ₜ t) +
            actFirstMiddle R L V W (M.coaction v ⊗ₜ t) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]; abel
  | tmul z w =>
    have h₁ (t : L ⊗[R] W) : TensorProduct.leftComm R V L W (⁅z, v⁆ ⊗ₜ t) =
        (actFirst W v).lTensor L (TensorProduct.leftComm R L L W (z ⊗ₜ t)) := by
      induction t with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul y w => simp [actFirst_tmul]
    have h₂ (s : L ⊗[R] V) : TensorProduct.assoc R L V W (⁅z, s⁆ ⊗ₜ w) =
        -bracketMiddle R L V W (s ⊗ₜ (z ⊗ₜ w)) + actFirstMiddle R L V W (s ⊗ₜ (z ⊗ₜ w)) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [lie_add, add_tmul, map_add, ha, hb]; abel
      | tmul y v =>
        rw [TensorProduct.LieModule.lie_tmul_right, add_tmul, map_add, assoc_tmul, assoc_tmul,
          bracketMiddle_tmul, actFirstMiddle_tmul, ← neg_tmul, lie_skew]
    have h₃ (d : L ⊗[R] L) : TensorProduct.assoc R L V W
        ((actionMap R L V).lTensor L (TensorProduct.assoc R L L V (d ⊗ₜ v)) ⊗ₜ w) =
          (actFirst W v).lTensor L (TensorProduct.assoc R L L W (d ⊗ₜ w)) := by
      induction d with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul a b => simp [actFirst_tmul, actionMap]
    rw [actFirst_tmul, tensorCoaction_tmul, M.coaction_lie, sub_tmul, map_sub, h₁, h₂, h₃,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    abel

/-- The operator `Ω`, after the coaction of the first factor. -/
theorem lTensor_casimir_assoc (s : L ⊗[R] V) (w : W) :
    (M.casimir N).lTensor L (TensorProduct.assoc R L V W (s ⊗ₜ w)) =
      (actSecond V w).lTensor L (M.coaction.lTensor L s) +
        actFirstMiddle R L V W (s ⊗ₜ N.coaction w) := by
  induction s with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]; abel
  | tmul y v =>
    have h (t : L ⊗[R] W) :
        y ⊗ₜ actFirst W v t = actFirstMiddle R L V W ((y ⊗ₜ v) ⊗ₜ t) := by
      induction t with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul z w => rw [actFirst_tmul, actFirstMiddle_tmul]
    rw [assoc_tmul, LinearMap.lTensor_tmul, casimir_tmul, tmul_add, h, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul]

/-- The operator `Ω`, after the coaction of the second factor. -/
theorem lTensor_casimir_leftComm (v : V) (t : L ⊗[R] W) :
    (M.casimir N).lTensor L (TensorProduct.leftComm R V L W (v ⊗ₜ t)) =
      (actFirst W v).lTensor L (N.coaction.lTensor L t) +
        actSecondMiddle R L V W (M.coaction v ⊗ₜ t) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]; abel
  | tmul z w =>
    have h (s : L ⊗[R] V) :
        z ⊗ₜ actSecond V w s = actSecondMiddle R L V W (s ⊗ₜ (z ⊗ₜ w)) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
      | tmul y v => rw [actSecond_tmul, actSecondMiddle_tmul]
    rw [leftComm_tmul, LinearMap.lTensor_tmul, casimir_tmul, tmul_add, h, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, add_comm]

/-- The operator `Ω` commutes with the coaction. -/
theorem tensorCoaction_comp_casimir :
    tensorCoaction M.coaction N.coaction ∘ₗ M.casimir N =
      (M.casimir N).lTensor L ∘ₗ tensorCoaction M.coaction N.coaction := by
  refine TensorProduct.ext' fun v w => ?_
  have hM := congrArg ((actSecond V w).lTensor L) (LinearMap.congr_fun M.comodule v)
  have hN := congrArg ((actFirst W v).lTensor L) (LinearMap.congr_fun N.comodule w)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub] at hM hN
  rw [LinearMap.comp_apply, LinearMap.comp_apply, casimir_tmul, map_add, tensorCoaction_actSecond,
    tensorCoaction_actFirst, hM, hN, tensorCoaction_tmul, map_add, lTensor_casimir_assoc,
    lTensor_casimir_leftComm]
  abel

/-- The operator `Ω` commutes with the action. -/
theorem casimir_lie (x : L) (t : V ⊗[R] W) : M.casimir N ⁅x, t⁆ = ⁅x, M.casimir N t⁆ := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [lie_add, map_add, ha, hb]
  | tmul v w =>
    have h₁ (s : L ⊗[R] V) :
        actSecond V w ⁅x, s⁆ + actSecond V ⁅x, w⁆ s = ⁅x, actSecond V w s⁆ := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [lie_add, map_add, ← ha, ← hb]; abel
      | tmul y v =>
        rw [actSecond_tmul, actSecond_tmul, TensorProduct.LieModule.lie_tmul_right,
          TensorProduct.LieModule.lie_tmul_right, map_add, actSecond_tmul, actSecond_tmul,
          leibniz_lie x y w, tmul_add]
        abel
    have h₂ (t : L ⊗[R] W) : actFirst W v ⁅x, t⁆ + actFirst W ⁅x, v⁆ t = ⁅x, actFirst W v t⁆ := by
      induction t with
      | zero => simp
      | add a b ha hb => simp only [lie_add, map_add, ← ha, ← hb]; abel
      | tmul y w =>
        rw [actFirst_tmul, actFirst_tmul, TensorProduct.LieModule.lie_tmul_right,
          TensorProduct.LieModule.lie_tmul_right, map_add, actFirst_tmul, actFirst_tmul,
          leibniz_lie x y v, add_tmul]
        abel
    have h₃ : ∀ d ∈ Submodule.span R {t : L ⊗[R] L | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
        actSecond V w ((actionMap R L V).lTensor L (TensorProduct.assoc R L L V (d ⊗ₜ v))) +
          actFirst W v ((actionMap R L W).lTensor L (TensorProduct.assoc R L L W (d ⊗ₜ w))) = 0 :=
      fun d hd => by
        induction hd using Submodule.span_induction with
        | mem d hd =>
          obtain ⟨a, b, rfl⟩ := hd
          simp [sub_tmul, actFirst_tmul, actSecond_tmul, actionMap]
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [add_tmul, map_add]
          rw [add_add_add_comm, ha, hb, add_zero]
        | smul r a _ ha => simp only [← smul_tmul', map_smul, ← smul_add, ha, smul_zero]
    have hx := h₃ _ (B.cobracket_mem_span x)
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, casimir_tmul, casimir_tmul, casimir_tmul,
      M.coaction_lie, N.coaction_lie, lie_add, map_sub, map_sub, ← h₁, ← h₂, ← sub_eq_zero,
      ← neg_eq_zero, ← hx]
    abel

/-- The operator `Ω` on a tensor product of Drinfeld–Yetter modules is a morphism. -/
theorem isHom_casimir : IsHom LieHom.id (M.tensor N) (M.tensor N) (M.casimir N) :=
  ⟨casimir_lie M N, (tensorCoaction_comp_casimir M N).symm⟩

end Casimir

section Hom

variable {V' W' : Type*} [AddCommGroup V'] [Module R V'] [LieRingModule L V'] [LieModule R L V']
  [AddCommGroup W'] [Module R W'] [LieRingModule L W'] [LieModule R L W']
  {K : DrinfeldYetterModule B U} {M : DrinfeldYetterModule B V} {M' : DrinfeldYetterModule B V'}
  {N : DrinfeldYetterModule B W} {N' : DrinfeldYetterModule B W'}

/-- The composite of two morphisms is a morphism. -/
theorem isHom_comp {f : U →ₗ[R] V} {g : V →ₗ[R] W} (hf : IsHom LieHom.id K M f)
    (hg : IsHom LieHom.id M N g) : IsHom LieHom.id K N (g ∘ₗ f) where
  map_lie x u := (congrArg g (hf.map_lie x u)).trans (hg.map_lie x (f u))
  map_coaction := by
    have h₁ : f.lTensor L ∘ₗ K.coaction = M.coaction ∘ₗ f := hf.map_coaction
    have h₂ : g.lTensor L ∘ₗ M.coaction = N.coaction ∘ₗ g := hg.map_coaction
    change (g ∘ₗ f).lTensor L ∘ₗ K.coaction = N.coaction ∘ₗ g ∘ₗ f
    rw [LinearMap.lTensor_comp, LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc, h₂,
      LinearMap.comp_assoc]

/-- The inverse of a bijective morphism is a morphism. -/
theorem isHom_symm {e : V ≃ₗ[R] W} (he : IsHom LieHom.id M N e.toLinearMap) :
    IsHom LieHom.id N M e.symm.toLinearMap where
  map_lie x w := e.injective (by
    have h := he.map_lie x (e.symm w)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm)
  map_coaction := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    have h : e.toLinearMap.lTensor L (M.coaction v) = N.coaction (e v) :=
      LinearMap.congr_fun he.map_coaction v
    change e.symm.toLinearMap.lTensor L (N.coaction (e v)) = M.coaction (e.symm (e v))
    rw [← h, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearEquiv.symm_comp,
      LinearMap.lTensor_id, LinearMap.id_apply, e.symm_apply_apply]

/-- The tensor product of two morphisms is a morphism. -/
theorem isHom_map {f : V →ₗ[R] V'} {g : W →ₗ[R] W'} (hf : IsHom LieHom.id M M' f)
    (hg : IsHom LieHom.id N N' g) :
    IsHom LieHom.id (M.tensor N) (M'.tensor N') (TensorProduct.map f g) where
  map_lie x t := by
    have h₁ (v : V) : f ⁅x, v⁆ = ⁅x, f v⁆ := hf.map_lie x v
    have h₂ (w : W) : g ⁅x, w⁆ = ⁅x, g w⁆ := hg.map_lie x w
    induction t with
    | zero => simp
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]
    | tmul v w => simp [TensorProduct.LieModule.lie_tmul_right, h₁, h₂]
  map_coaction := by
    refine TensorProduct.ext' fun v w => ?_
    have hf' : f.lTensor L (M.coaction v) = M'.coaction (f v) :=
      LinearMap.congr_fun hf.map_coaction v
    have hg' : g.lTensor L (N.coaction w) = N'.coaction (g w) :=
      LinearMap.congr_fun hg.map_coaction w
    have h₁ (s : L ⊗[R] V) : (TensorProduct.map f g).lTensor L
        (TensorProduct.assoc R L V W (s ⊗ₜ w)) =
          TensorProduct.assoc R L V' W' (f.lTensor L s ⊗ₜ g w) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul a v => simp
    have h₂ (t : L ⊗[R] W) : (TensorProduct.map f g).lTensor L
        (TensorProduct.leftComm R V L W (v ⊗ₜ t)) =
          TensorProduct.leftComm R V' L W' (f v ⊗ₜ g.lTensor L t) := by
      induction t with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul a w => simp
    change (TensorProduct.map f g).lTensor L (tensorCoaction M.coaction N.coaction (v ⊗ₜ w)) =
      tensorCoaction M'.coaction N'.coaction (f v ⊗ₜ g w)
    rw [tensorCoaction_tmul, map_add, h₁, h₂, tensorCoaction_tmul, hf', hg']

variable (K M N)

/-- The flip of a tensor product is a morphism. -/
theorem isHom_comm :
    IsHom LieHom.id (M.tensor N) (N.tensor M) (TensorProduct.comm R V W).toLinearMap where
  map_lie x t := by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]
    | tmul v w => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]
  map_coaction := by
    refine TensorProduct.ext' fun v w => ?_
    have h₁ (s : L ⊗[R] V) : (TensorProduct.comm R V W).toLinearMap.lTensor L
        (TensorProduct.assoc R L V W (s ⊗ₜ w)) = TensorProduct.leftComm R W L V (w ⊗ₜ s) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
      | tmul a v => simp
    have h₂ (t : L ⊗[R] W) : (TensorProduct.comm R V W).toLinearMap.lTensor L
        (TensorProduct.leftComm R V L W (v ⊗ₜ t)) = TensorProduct.assoc R L W V (t ⊗ₜ v) := by
      induction t with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
      | tmul a w => simp
    change (TensorProduct.comm R V W).toLinearMap.lTensor L
      (tensorCoaction M.coaction N.coaction (v ⊗ₜ w)) =
        tensorCoaction N.coaction M.coaction (w ⊗ₜ v)
    rw [tensorCoaction_tmul, map_add, h₁, h₂, tensorCoaction_tmul, add_comm]

/-- The reassociation of a tensor product of three modules is a morphism. -/
theorem isHom_assoc : IsHom LieHom.id ((K.tensor M).tensor N) (K.tensor (M.tensor N))
    (TensorProduct.assoc R U V W).toLinearMap where
  map_lie x t := by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]
    | tmul t w =>
      induction t with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, lie_add, map_add, ha, hb]
      | tmul u v =>
        simp only [TensorProduct.LieModule.lie_tmul_right, add_tmul, tmul_add, map_add,
          LinearEquiv.coe_coe, assoc_tmul, add_assoc, LieHom.id_apply]
  map_coaction := by
    refine TensorProduct.ext_threefold fun u v w => ?_
    let f := (TensorProduct.assoc R U V W).toLinearMap.lTensor L
    have h₁ (s : L ⊗[R] U) : f (TensorProduct.assoc R L (U ⊗[R] V) W
        (TensorProduct.assoc R L U V (s ⊗ₜ v) ⊗ₜ w)) =
          TensorProduct.assoc R L U (V ⊗[R] W) (s ⊗ₜ (v ⊗ₜ w)) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul a u => simp [f]
    have h₂ (s : L ⊗[R] V) : f (TensorProduct.assoc R L (U ⊗[R] V) W
        (TensorProduct.leftComm R U L V (u ⊗ₜ s) ⊗ₜ w)) =
          TensorProduct.leftComm R U L (V ⊗[R] W)
            (u ⊗ₜ TensorProduct.assoc R L V W (s ⊗ₜ w)) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
      | tmul a v => simp [f]
    have h₃ (s : L ⊗[R] W) : f (TensorProduct.leftComm R (U ⊗[R] V) L W ((u ⊗ₜ v) ⊗ₜ s)) =
          TensorProduct.leftComm R U L (V ⊗[R] W)
            (u ⊗ₜ TensorProduct.leftComm R V L W (v ⊗ₜ s)) := by
      induction s with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul a w => simp [f]
    change f (tensorCoaction (tensorCoaction K.coaction M.coaction) N.coaction
        ((u ⊗ₜ v) ⊗ₜ w)) =
      tensorCoaction K.coaction (tensorCoaction M.coaction N.coaction) (u ⊗ₜ (v ⊗ₜ w))
    rw [tensorCoaction_tmul, tensorCoaction_tmul, add_tmul, map_add, map_add, map_add, h₁, h₂, h₃,
      tensorCoaction_tmul, tensorCoaction_tmul, tmul_add, map_add, add_assoc]

/-- The endomorphisms of a Drinfeld–Yetter module. -/
def endSubalgebra : Subalgebra R (Module.End R V) where
  carrier := {f | IsHom LieHom.id M M f}
  mul_mem' hf hg := isHom_comp hg hf
  add_mem' {f g} hf hg :=
    { map_lie x v := by
        rw [LinearMap.add_apply, hf.map_lie, hg.map_lie, LinearMap.add_apply, lie_add]
      map_coaction := by
        have hf' : f.lTensor L ∘ₗ M.coaction = M.coaction ∘ₗ f := hf.map_coaction
        have hg' : g.lTensor L ∘ₗ M.coaction = M.coaction ∘ₗ g := hg.map_coaction
        change (f + g).lTensor L ∘ₗ M.coaction = M.coaction ∘ₗ (f + g)
        rw [LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add, hf', hg'] }
  algebraMap_mem' r :=
    { map_lie x v := by simp [Module.algebraMap_end_apply]
      map_coaction := by
        refine LinearMap.ext fun v => ?_
        change (algebraMap R (Module.End R V) r).lTensor L (M.coaction v) = _
        have h : (algebraMap R (Module.End R V) r).lTensor L = r • LinearMap.id :=
          TensorProduct.ext' fun x v => by simp [Module.algebraMap_end_apply]
        rw [h, LinearMap.comp_apply, Module.algebraMap_end_apply, map_smul]
        rfl }

end Hom

section Constraints

variable (K : DrinfeldYetterModule B U) (M : DrinfeldYetterModule B V)
  (N : DrinfeldYetterModule B W)

/-- The operator `Ω₁₂` is a morphism. -/
theorem casimirOneTwo_mem : casimirOneTwo K M W ∈ endSubalgebra (K.tensor (M.tensor N)) := by
  have h : IsHom LieHom.id ((K.tensor M).tensor N) ((K.tensor M).tensor N)
      ((K.casimir M).rTensor W) :=
    isHom_map (isHom_casimir K M) (endSubalgebra N).one_mem
  exact isHom_comp (isHom_symm (isHom_assoc K M N)) (isHom_comp h (isHom_assoc K M N))

/-- The operator `Ω₂₃` is a morphism. -/
theorem casimirTwoThree_mem : casimirTwoThree M N U ∈ endSubalgebra (K.tensor (M.tensor N)) :=
  isHom_map (endSubalgebra K).one_mem (isHom_casimir M N)

/-- The terms of the associativity constraint of the Drinfeld category are morphisms. -/
theorem isHom_assocHom (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) (n : ℕ) :
    IsHom LieHom.id ((K.tensor M).tensor N) (K.tensor (M.tensor N)) (assocHom Φ K M N n) := by
  rw [assocHom, FormalHom.comp_const]
  exact isHom_comp (isHom_assoc K M N) (Associator.coeff_eval_mem Φ _ (casimirOneTwo_mem K M N)
    (casimirTwoThree_mem K M N) n)

/-- The terms of the inverse of the associativity constraint are morphisms. -/
theorem isHom_assocInv (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) (n : ℕ) :
    IsHom LieHom.id (K.tensor (M.tensor N)) ((K.tensor M).tensor N) (assocInv Φ K M N n) := by
  rw [assocInv, FormalHom.const_comp]
  exact isHom_comp (Associator.coeff_eval_mem Φ _ (casimirTwoThree_mem K M N)
    (casimirOneTwo_mem K M N) n) (isHom_symm (isHom_assoc K M N))

variable [Algebra ℚ R]

/-- The terms of the braiding of the Drinfeld category are morphisms. -/
theorem isHom_braidHom (n : ℕ) :
    IsHom LieHom.id (M.tensor N) (N.tensor M) (braidHom M N n) := by
  have h : FormalHom.ofSeries (PowerSeries.halfExp R (M.casimir N : Module.End R (V ⊗[R] W))) n ∈
      endSubalgebra (M.tensor N) := by
    rw [FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp]
    exact Subalgebra.smul_mem _ (pow_mem (isHom_casimir M N) n) _
  rw [braidHom, FormalHom.const_comp]
  exact isHom_comp h (isHom_comm M N)

/-- The terms of the inverse of the braiding are morphisms. -/
theorem isHom_braidInv (n : ℕ) :
    IsHom LieHom.id (N.tensor M) (M.tensor N) (braidInv M N n) := by
  have h : FormalHom.ofSeries (PowerSeries.halfExp R (-M.casimir N : Module.End R (V ⊗[R] W))) n ∈
      endSubalgebra (M.tensor N) := by
    rw [FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp]
    exact Subalgebra.smul_mem _ (pow_mem (neg_mem (isHom_casimir M N)) n) _
  rw [braidInv, FormalHom.comp_const]
  exact isHom_comp (isHom_symm (isHom_comm M N)) h

end Constraints

end Published.LieBialgebra.DrinfeldYetterModule
