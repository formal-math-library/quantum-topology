import Canon.Lemmas.FurtherTheory.OblomkovSlice.Equivalence
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Projection

/-!
# Push-forward and the slice

The pullback along the projections to the slices of the action of `G` commutes with the derived
quotient by a copy of `B` other than the first, pushed forward along the projection that forgets it.

## Main definitions

* `FurtherTheory.GSlice.slicePullbackPushIso`: the isomorphism, natural by
  `FurtherTheory.GSlice.slicePullbackPushIso_naturality`.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory.GSlice

variable {n ℓ : ℕ} (P : (configurationSpace n (ℓ + 2)).Projection (configurationSpace n (ℓ + 1)))
  (hP : ∀ z, ConfigPoint.g (P.toMorphism.toFun z) 0 = ConfigPoint.g z 0)

/-- A projection in the coordinates of the slice. -/
theorem sliceProjection_equiv_toSlice (z : (configurationSpace n (ℓ + 2)).Point) :
    (sliceProjection P hP).equiv (toSlice z) =
      (toSlice (P.equiv z).1, (frame z)⁻¹ • (P.equiv z).2) := by
  have e : ofSlice (toSlice z) = (frame z)⁻¹ • z := by
    rw [eq_inv_smul_iff, frame_smul_ofSlice]
  have h : forgetG n (ℓ + 1) (restrictHom _ n (Fin.succAboveOrderEmb P.copy) (frame z)) = 1 := rfl
  show (toSlice (P.equiv (ofSlice (toSlice z))).1, (P.equiv (ofSlice (toSlice z))).2) = _
  rw [e, P.equiv_smul, toSlice_smul, map_inv, map_inv, h, inv_one, one_smul]

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup Unit n (ℓ + 2)) W) (hk : P.copy ≠ 0)

include hk in
/-- The torus of a copy other than the first is the same in both groups. -/
theorem stabilize_copyTorus (c : Fin n → ℂˣ) :
    stabilize n (ℓ + 1) (strongIncl Unit n (ℓ + 2) (copyTorus Unit P.copy c)) =
      strongIncl (GL (Fin n) ℂ) n (ℓ + 2) (copyTorus (GL (Fin n) ℂ) P.copy c) := by
  refine Prod.ext ?_ rfl
  show ((borelDiag (Function.update (1 : Fin (ℓ + 2) → Fin n → ℂˣ) P.copy c 0) :
    borelSubgroup n) : GL (Fin n) ℂ) = 1
  rw [Function.update_of_ne hk.symm, Pi.one_apply, map_one]
  rfl

include hk in
/-- Inserting a copy other than the first commutes with the embedding of the stabilizer. -/
theorem extendHom_stabilize (h : EquivGroup Unit n (ℓ + 1)) :
    extendHom (GL (Fin n) ℂ) n P.copy (stabilize n ℓ h) =
      stabilize n (ℓ + 1) (extendHom Unit n P.copy h) := by
  refine Prod.ext ?_ rfl
  show ((h.2.1 0 : borelSubgroup n) : GL (Fin n) ℂ) =
    ((P.copy.insertNth (α := fun _ => borelSubgroup n) 1 h.2.1 0 : borelSubgroup n) : GL (Fin n) ℂ)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hk
  rw [← hj]
  conv_rhs => rw [← Fin.succ_succAbove_zero j]
  rw [Fin.insertNth_apply_succAbove]

include hk in
/-- The invariant forms on the fibre are the same for both projections. -/
theorem fibreModule_sliceProjection :
    (sliceProjection P hP).fibreModule ρ = P.fibreModule (inflateRep ρ) := by
  have h : ∀ c w, (sliceProjection P hP).torusAction ρ c w = P.torusAction (inflateRep ρ) c w := by
    intro c w
    refine funext fun V => funext fun (y : P.fibre.Point) => ?_
    show (monomialWeight Unit (V.map (Root.inner P.copy)) (copyTorus Unit P.copy c) : ℂ) •
        ρ (strongIncl Unit n (ℓ + 2) (copyTorus Unit P.copy c))
          (w V (stabilize n (ℓ + 1) (strongIncl Unit n (ℓ + 2) (copyTorus Unit P.copy c))⁻¹ • y)) =
      (monomialWeight (GL (Fin n) ℂ) (V.map (Root.inner P.copy)) (copyTorus _ P.copy c) : ℂ) •
        ρ (strongIncl Unit n (ℓ + 2) (copyTorus Unit P.copy c))
          (w V ((strongIncl (GL (Fin n) ℂ) n (ℓ + 2) (copyTorus _ P.copy c))⁻¹ • y))
    rw [map_inv, stabilize_copyTorus P hk, ← monomialWeight_snd]
    rfl
  exact Submodule.ext fun w => and_congr Iff.rfl (forall_congr' fun c => Eq.congr (h c w) rfl)

/-- The values of the push-forward on the slice are those of the push-forward. -/
def fibreEquiv : (sliceProjection P hP).fibreModule ρ ≃ₗ[ℂ] P.fibreModule (inflateRep ρ) :=
  LinearEquiv.ofEq _ _ (fibreModule_sliceProjection P hP ρ hk)

/-- The smaller groups act in the same way on the invariant forms on the fibre. -/
theorem fibreEquiv_fibreRep (h : EquivGroup Unit n (ℓ + 1))
    (w : (sliceProjection P hP).fibreModule ρ) :
    fibreEquiv P hP ρ hk ((sliceProjection P hP).fibreRep ρ h w) =
      P.fibreRep (inflateRep ρ) (stabilize n ℓ h) (fibreEquiv P hP ρ hk w) := by
  refine Subtype.ext (funext fun V => funext fun y => ?_)
  show ((h.2.2.2 : ℂ)⁻¹ ^ V.card) • ρ (extendHom Unit n P.copy h)
      (w.1 V (stabilize n (ℓ + 1) (extendHom Unit n P.copy h)⁻¹ • y)) =
    ((h.2.2.2 : ℂ)⁻¹ ^ V.card) • ρ (extendHom Unit n P.copy h)
      (w.1 V ((extendHom (GL (Fin n) ℂ) n P.copy (stabilize n ℓ h))⁻¹ • y))
  rw [map_inv, extendHom_stabilize P hk]

/-- Extension of forms commutes with flattening. -/
theorem flattenFibre_extendForm
    (m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → (sliceProjection P hP).fibreModule ρ) :
    P.flattenFibre (inflateRep ρ) (extendForm (P.fibreRep (inflateRep ρ))
        fun U x => fibreEquiv P hP ρ hk (m U x)) =
      extendForm (inflateRep ρ) ((sliceProjection P hP).flattenFibre ρ m) := by
  funext T z
  have h : frame z = extendHom (GL (Fin n) ℂ) n P.copy (frame (P.equiv z).1) := by
    refine Prod.ext (hP z).symm (Prod.ext (funext fun j => ?_) rfl)
    cases j using Fin.succAboveCases P.copy <;> simp [frame, extendHom]
  have e := sliceProjection_equiv_toSlice P hP z
  rw [extendForm_apply, inflateRep_frame, Module.End.one_apply]
  show _ • P.rawRep _ _ _ _ _ = _ • (m _ ((sliceProjection P hP).equiv (toSlice z)).1).1 _
    ((sliceProjection P hP).equiv (toSlice z)).2
  rw [e, BorelSpace.Projection.rawRep_apply, ← h, inflateRep_frame, Module.End.one_apply,
    show ((frame (P.equiv z).1).2.2.2 : ℂ) = 1 from rfl, inv_one, one_pow, one_smul]
  rfl

variable {F : (configurationSpace n (ℓ + 1)).Point → ℂ} {F₀ : (sliceSpace n ℓ).Point → ℂ}
  (hF : ∀ z, F₀ (toSlice z) = F z)

include hF in
/-- A potential pulled back along both projections. -/
theorem potential_sliceProjection (z : (configurationSpace n (ℓ + 2)).Point) :
    F₀ ((sliceProjection P hP).toMorphism.toFun (toSlice z)) = F (P.toMorphism.toFun z) :=
  (congrArg (fun q => F₀ q.1) (sliceProjection_equiv_toSlice P hP z)).trans (hF _)

variable (X : MixedFactorization (sliceSpace n (ℓ + 1))
  fun p => F₀ ((sliceProjection P hP).toMorphism.toFun p))

/-- The total operators of the push-forward on the slice and of the push-forward correspond. -/
theorem fibreEquiv_total
    {m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point →
      (sliceProjection P hP).fibreModule X.rep}
    (hm : m ∈ (sliceSpace n ℓ).cochains ((sliceProjection P hP).fibreModule X.rep)) :
    (fun T p => fibreEquiv P hP X.rep hk (((sliceProjection P hP).pushObj X).total m T p)) =
      (restrictObj (P.pushObj (inflateObj X (potential_sliceProjection P hP hF))) hF).total
        fun T p => fibreEquiv P hP X.rep hk (m T p) := by
  let K := inflateObj X (potential_sliceProjection P hP hF)
  let m' : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → (P.pushObj K).carrier :=
    fun T p => fibreEquiv P hP X.rep hk (m T p)
  have hm' : m' ∈ (sliceSpace n ℓ).cochains (P.pushObj K).carrier := fun T =>
    linearMap_comp_mem_regularMaps (fibreEquiv P hP X.rep hk).toLinearMap (hm T)
  refine extendForm_injective (ρ := (P.pushObj K).rep) (P.flattenFibre_injective K.rep ?_)
  refine (flattenFibre_extendForm P hP X.rep hk _).trans ?_
  refine (congrArg (extendForm (inflateRep X.rep))
    ((sliceProjection P hP).flatten_total X hm)).trans ?_
  refine Eq.trans ?_ (congrArg (P.flattenFibre K.rep)
    (extendForm_totalOp_restrict (X := P.pushObj K) hm').symm)
  refine Eq.trans ?_ (P.flatten_total K (extendForm_mem_cochains (P.pushObj K).rational hm')).symm
  refine Eq.trans ?_ (congrArg K.total (flattenFibre_extendForm P hP X.rep hk m).symm)
  exact (totalOp_inflate ((sliceProjection P hP).flatten_mem_cochains X.rep hm)).symm

/-- The push-forward on the slice is the restriction of the push-forward. -/
def pushRestrictIso : (sliceProjection P hP).pushObj X ≅
    restrictObj (P.pushObj (inflateObj X (potential_sliceProjection P hP hF))) hF :=
  pointwiseIso (fun _ => fibreEquiv P hP X.rep hk) (fun _ => const_mem_regularMaps _)
    (fun _ => const_mem_regularMaps _) (fun _ _ => rfl)
    (fun s _ w => fibreEquiv_fibreRep P hP X.rep hk (strongIncl Unit n (ℓ + 1) s) w)
    fun w => fibreEquiv_total P hP hk hF X (BorelSpace.const_mem_cochains w)

/-- The pullback of the push-forward on the slice is the push-forward of the pullback. -/
def slicePullbackPushIso : (slicePullback hF).obj ((sliceProjection P hP).pushObj X) ≅
    P.pushObj ((slicePullback (potential_sliceProjection P hP hF)).obj X) :=
  (slicePullback hF).mapIso (pushRestrictIso P hP hk hF X) ≪≫ slicePullbackRestrictIso hF _

/-- The action of that isomorphism on extended forms. -/
theorem act_slicePullbackPushIso
    (m : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point →
      ((sliceProjection P hP).pushObj X).carrier) :
    (configurationSpace n (ℓ + 1)).act ((sliceProjection P hP).pushObj X).sign
        (P.pushObj (inflateObj X (potential_sliceProjection P hP hF))).sign
        (slicePullbackPushIso P hP hk hF X).hom.field
        (extendForm (inflateRep ((sliceProjection P hP).pushObj X).rep) m) =
      extendForm (P.fibreRep (inflateRep X.rep)) fun T p => fibreEquiv P hP X.rep hk (m T p) := by
  let Y := P.pushObj (inflateObj X (potential_sliceProjection P hP hF))
  let m' : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → Y.carrier :=
    fun T p => fibreEquiv P hP X.rep hk (m T p)
  have h : (sliceSpace n ℓ).act ((sliceProjection P hP).pushObj X).sign Y.sign
      (pushRestrictIso P hP hk hF X).hom.field m = m' :=
    BorelSpace.act_single_empty_of_even (L := fun _ => (fibreEquiv P hP X.rep hk).toLinearMap)
      ((sliceProjection P hP).pushObj X).sign_sign (fun _ _ => rfl) m
  have h' := act_inflate (pushRestrictIso P hP hk hF X).hom.homogeneous m
  refine (BorelSpace.act_compField Y.sign_sign _ _ _).trans ((congrArg _ (h'.trans
    (congrArg (extendForm (inflateRep (restrictRep Y.rep))) h))).trans ?_)
  exact (BorelSpace.act_single_empty_of_even (L := fun z => (frameEquiv Y.rep z).toLinearMap)
    Y.sign_sign (fun z w => Y.sign_rep (frame z) w) _).trans
      (frameEquiv_extendForm Y.rep (restrictRep Y.rep) m')

variable {X} {X' : MixedFactorization (sliceSpace n (ℓ + 1))
  fun p => F₀ ((sliceProjection P hP).toMorphism.toFun p)}

/-- That isomorphism is natural. -/
theorem slicePullbackPushIso_naturality (f : X ⟶ X') :
    (slicePullback hF).map ((sliceProjection P hP).pushMap f) ≫
        (slicePullbackPushIso P hP hk hF X').hom =
      (slicePullbackPushIso P hP hk hF X).hom ≫
        P.pushMap ((slicePullback (potential_sliceProjection P hP hF)).map f) := by
  let K := inflateObj X (potential_sliceProjection P hP hF)
  let K' := inflateObj X' (potential_sliceProjection P hP hF)
  let A := (sliceProjection P hP).pushObj X
  let A' := (sliceProjection P hP).pushObj X'
  refine EquivariantFactorization.Hom.ext (BorelSpace.field_ext_of_const (σ := A.sign)
    (σ' := (P.pushObj K').sign) fun (w : A.carrier) => ?_)
  rw [← extendForm_single_const A.rep w]
  refine (BorelSpace.act_compField A'.sign_sign _ _ _).trans ?_
  refine Eq.trans ?_ (BorelSpace.act_compField (P.pushObj K).sign_sign _ _ _).symm
  let c : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → A.carrier := Forms.single ∅ fun _ => w
  have hc : c ∈ (sliceSpace n ℓ).cochains A.carrier := BorelSpace.const_mem_cochains w
  let c' : Finset (Root n (ℓ + 1)) → (sliceSpace n ℓ).Point → (P.pushObj K).carrier :=
    fun T p => fibreEquiv P hP X.rep hk (c T p)
  have hc' : extendForm (P.pushObj K).rep c' ∈
      (configurationSpace n (ℓ + 1)).cochains (P.pushObj K).carrier :=
    extendForm_mem_cochains (P.pushObj K).rational fun T =>
      linearMap_comp_mem_regularMaps (fibreEquiv P hP X.rep hk).toLinearMap (hc T)
  refine (congrArg _ (act_inflate ((sliceProjection P hP).pushMap f).homogeneous c)).trans ?_
  refine (act_slicePullbackPushIso P hP hk hF X' _).trans ?_
  refine Eq.trans ?_ (congrArg _ (act_slicePullbackPushIso P hP hk hF X c).symm)
  refine P.flattenFibre_injective K'.rep ((flattenFibre_extendForm P hP X'.rep hk _).trans ?_)
  refine (congrArg _ (BorelSpace.Projection.flatten_act_pushField X.sign_rep X'.sign_rep X.sign_sign
    ((sliceProjection P hP).isFibreOperator_act X.sign_sign f.homogeneous) hc)).trans ?_
  refine Eq.trans ?_ (BorelSpace.Projection.flatten_act_pushField K.sign_rep K'.sign_rep K.sign_sign
    (P.isFibreOperator_act K.sign_sign
      (inflateMap (potential_sliceProjection P hP hF) f).homogeneous) hc').symm
  refine Eq.trans ?_ (congrArg _ (flattenFibre_extendForm P hP X.rep hk c).symm)
  exact (act_inflate f.homogeneous _).symm

end FurtherTheory.GSlice
