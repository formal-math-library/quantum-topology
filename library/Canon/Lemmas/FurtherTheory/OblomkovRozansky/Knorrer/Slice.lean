import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.FurtherTheory.OblomkovRozansky.UpperSpace
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PushAdjunction
import Canon.OblomkovRozansky.KnorrerReduction

/-!
# The Knörrer reduction as a push-forward

The Knörrer reduction is the push-forward, along the projection of the upper space to the reduced
space, of the restriction to the upper space, twisted by the determinant of the normal bundle.  Its
vectors are maps from the fibre; evaluated at a point and translated there from the slice `g₁ = 1`,
they map its pullback to the restriction.  Every map from a pulled back factorization to the
restriction factors through this evaluation in exactly one way, also up to homotopy.

## Main definitions

* `FurtherTheory.upperRestriction n`: the twisted restriction.
* `FurtherTheory.upperCounit X`: the evaluation.
* `FurtherTheory.knorrerAdjunction`: if the twisted restriction has a left adjoint, then the Knörrer
  reduction is right adjoint to the pullback followed by that left adjoint.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ}

/-! ### The slice in the upper space -/

/-- The point of the upper space over `r` with `g₁ = 1` and `Y₁ = A`. -/
def upperSlice (r : (reducedSpace n).Point) (A : (sliceFibre n).Point) : (upperSpace n).Point :=
  ⟨slicePoint r A, fun i j h => by
    show ((1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val) i j = 0
    simpa using r.upper h⟩

/-- The matrix `Y₁` of a point of the upper space. -/
def upperFibre (z : (upperSpace n).Point) : (sliceFibre n).Point :=
  ⟨ConfigPoint.Y z.1 0, ConfigPoint.Y_strict z.1 0⟩

theorem upperProjection_upperSlice (r : (reducedSpace n).Point) (A : (sliceFibre n).Point) :
    (upperProjection n).toFun (upperSlice r A) = r := by
  refine ReducedPoint.ext ?_ ?_ rfl
  · show (1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val = r.X
    simp
  · show (1 : GL (Fin n) ℂ)⁻¹ * r.g = r.g
    simp

theorem comp_upperSlice_mem {a : (upperSpace n).Point → ℂ} (ha : a ∈ (upperSpace n).ring) :
    (fun q : (reducedSpace n).Point × (sliceFibre n).Point => a (upperSlice q.1 q.2)) ∈
      prodRing (reducedSpace n).ring (sliceFibre n).ring := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact comp_slicePoint_mem hb

/-! ### Evaluation -/

section Evaluation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) V)

/-- A form on the reduced space, pulled back to the upper space. -/
abbrev upperPull (m : Finset (Root n 2) → (reducedSpace n).Point → W) :
    Finset (Root n 2) → (upperSpace n).Point → W :=
  fun T z => m T ((upperProjection n).toFun z)

theorem upperPull_mem_cochains {m : Finset (Root n 2) → (reducedSpace n).Point → W}
    (hm : m ∈ (reducedSpace n).cochains W) : upperPull m ∈ (upperSpace n).cochains W := fun T =>
  comp_mem_regularMaps (upperProjection n).toFun (upperProjection n).regular (hm T)

theorem upperPull_const (w : W) :
    upperPull (Forms.single ∅ fun _ : (reducedSpace n).Point => w) = Forms.single ∅ fun _ => w :=
  (upperProjection_pull _).symm.trans (Forms.reindex_single_empty _ _ _)

/-- The evaluation of a map from the fibre at a point of the upper space, translated from the
slice. -/
def upperEval (z : (upperSpace n).Point) : fibreMaps n V →ₗ[ℂ] V :=
  ρ (groupIncl (ConfigPoint.g z.1 0)) ∘ₗ LinearMap.proj (upperFibre z) ∘ₗ (fibreMaps n V).subtype

/-- The evaluation of a form on the reduced space with values in the maps from the fibre. -/
def evalForm (m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n V) :
    Finset (Root n 2) → (upperSpace n).Point → V :=
  fun T z => upperEval ρ z (upperPull m T z)

theorem evalForm_injective : Function.Injective (evalForm ρ) := fun m m' h =>
  funext fun T => funext fun r => Subtype.ext (funext fun A => by
    have hA : ∀ u : fibreMaps n V, upperEval ρ (upperSlice r A) u = u.1 A := fun u => by
      show ρ 1 (u.1 A) = u.1 A
      rw [map_one]
      rfl
    have e := congrFun (congrFun h T) (upperSlice r A)
    rwa [evalForm, evalForm, upperPull, upperPull, upperProjection_upperSlice, hA, hA] at e)

variable {ρ}

/-- A map fixed by `G` is the evaluation of its values on the slice. -/
theorem upperEval_eq {u : fibreMaps n V} {z : (upperSpace n).Point} {M : (upperSpace n).Point → V}
    (h : u.1 (upperFibre z) = M (upperSlice ((upperProjection n).toFun z) (upperFibre z)))
    (hfix : ∀ g, (upperSpace n).mapRep ρ (groupIncl g) M = M) : upperEval ρ z u = M z := by
  conv_rhs => rw [← hfix (ConfigPoint.g z.1 0), mapRep_apply]
  refine congrArg _ (h.trans (congrArg M ?_))
  rw [eq_inv_smul_iff]
  exact Subtype.ext (groupIncl_smul_slicePoint z)

theorem upperEval_mem (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (u : fibreMaps n V) :
    (fun z => upperEval ρ z u) ∈ regularMaps (upperSpace n).ring V := by
  obtain ⟨f, hf, hfix, hu⟩ := exists_lift_slicePoint hρ u
  rw [show (fun z => upperEval ρ z u) = fun z => f ((upperInclusion n).toFun z) from
    funext fun z => upperEval_eq (M := fun z => f ((upperInclusion n).toFun z)) (hu _ _).symm
      fun g => funext fun z => congrFun (hfix g) z.1]
  exact comp_mem_regularMaps _ (upperInclusion n).regular hf

theorem evalForm_of_isSliceForm {m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n V}
    {M : Finset (Root n 2) → (configurationSpace n 2).Point → V} (h : IsSliceForm m M)
    (hfix : ∀ T g, (configurationSpace n 2).mapRep ρ (groupIncl g) (M T) = M T) :
    evalForm ρ m = fun T z => M T z.1 :=
  funext fun T => funext fun _ => upperEval_eq (M := fun z => M T z.1) (h T _ _)
    fun g => funext fun z => congrFun (hfix T g) z.1

end Evaluation

/-! ### The twisted restriction -/

variable (n) in
/-- The character of `G × B² × T_sc` on the determinant of the normal bundle of the upper space. -/
def normalCharacter : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  (topCharacter n).toHomUnits.comp (upperProjection n).groupHom

theorem normalCharacter_mem : (fun h => (normalCharacter n h : ℂ)) ∈
    equivGroupRing (regularFunctions (Fin n) ℂ) n 2 :=
  (upperProjection n).groupHom_regular topCharacter_mem

theorem card_root_eq_finrank : Module.finrank ℂ (strictUpper n) = Fintype.card (Root n 1) :=
  Module.finrank_eq_card_basis (strictBasis n)

/-- The normal bundle has the entries of `Ad_{g₁}⁻¹ X` below the diagonal as coordinates. -/
theorem coe_normalCharacter (h : EquivGroup (GL (Fin n) ℂ) n 2) :
    (normalCharacter n h : ℂ) = ∏ a : Root n 1, (h.2.1 0 : GL (Fin n) ℂ).val a.col a.col *
      ((h.2.1 0 : GL (Fin n) ℂ).val a.row a.row)⁻¹ * (h.2.2.1 : ℂ)⁻¹ ^ 2 * (h.2.2.2 : ℂ)⁻¹ := by
  have hd : ∀ i, ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val i i = ((h.2.1 0 : GL (Fin n) ℂ).val i i)⁻¹ :=
    fun i => eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (h.2.1 0) i)
  refine (topCharacter_apply _).trans ?_
  show LinearMap.det (strictConj n (h.2.1 0)⁻¹) * (((h.2.2.1 ^ 2 * h.2.2.2)⁻¹ ^
    Module.finrank ℂ (strictUpper n) : ℂˣ) : ℂ) = _
  rw [det_strictConj, card_root_eq_finrank, Units.val_pow_eq_pow_val, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Subgroup.coe_inv, inv_inv, hd]
  push_cast
  ring

variable (n) in
/-- The restriction to the upper space, twisted by the determinant of the normal bundle in degree
`dim 𝔫`. -/
def upperRestriction : MixedFactorization (configurationSpace n 2) (potential n) ⥤
    MixedFactorization (upperSpace n) fun z => potential n ((upperInclusion n).toFun z) :=
  (upperInclusion n).pullback ⋙ characterTwist (normalCharacter n) normalCharacter_mem ⋙
    shiftParity (Module.finrank ℂ (strictUpper n))

variable {X Y : MixedFactorization (configurationSpace n 2) (potential n)}

theorem comap_upperInclusion {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Finset (Root n 2) → (configurationSpace n 2).Point → V) :
    (upperInclusion n).comap M = fun T z => M T z.1 := by
  funext T z
  conv_lhs =>
    rw [← Finset.map_refl (s := T), ← mapCopy_inclusion (S := configurationSpace n 2)
      (Z := upperLocus n)]
  exact congrFun (Forms.comap_apply_map _ _ T) z

/-- The total operator of the twisted restriction on restricted forms. -/
theorem total_upperRestriction {M : Finset (Root n 2) → (configurationSpace n 2).Point → X.carrier}
    (hM : M ∈ (configurationSpace n 2).cochains X.carrier) :
    ((upperRestriction n).obj X).total (fun T z => M T z.1) = fun T z => X.total M T z.1 := by
  have h := (upperInclusion n).comap_totalOp X.rational X.sign X.diff hM
  rw [comap_upperInclusion M, comap_upperInclusion (X.total M)] at h
  exact (congrFun (totalOp_pow_smul _ _) _).trans
    ((EquivariantFactorization.twist_total (twistCharacter _ normalCharacter_mem) _).trans h)

/-- A restricted map on restricted forms. -/
theorem actMap_upperRestriction_map (f : X ⟶ Y)
    (M : Finset (Root n 2) → (configurationSpace n 2).Point → X.carrier) :
    actMap ((upperRestriction n).map f) (fun T z => M T z.1) = fun T z => actMap f M T z.1 := by
  have h := (upperInclusion n).act_comap X.sign Y.sign f.field M
  rw [comap_upperInclusion M, comap_upperInclusion (actMap f M)] at h
  exact (congrFun (act_pow_smul _ _) _).trans h

/-! ### The evaluation as a map of factorizations -/

variable {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}

theorem total_upperPull {m : Finset (Root n 2) → (reducedSpace n).Point → E.carrier}
    (hm : m ∈ (reducedSpace n).cochains E.carrier) :
    (upperPullbackObj E).total (upperPull m) = upperPull (E.total m) := by
  have h := totalOp_upperProjection hm
  rw [upperProjection_pull m, upperProjection_pull (E.total m), upperProjection_pull E.diff] at h
  exact h

theorem sign_upperEval (z : (upperSpace n).Point) (u : fibreMaps n X.carrier) :
    ((upperRestriction n).obj X).sign (upperEval X.rep z u) =
      upperEval X.rep z ((knorrerReductionObj X).sign u) := by
  show (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • X.sign (X.rep _ (u.1 (upperFibre z))) =
    X.rep _ ((-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • X.sign (u.1 (upperFibre z)))
  rw [map_smul, X.sign_rep]

theorem upperEval_smul (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (upperSpace n).Point)
    (u : fibreMaps n X.carrier) :
    upperEval X.rep (h • z) ((upperPullbackObj (knorrerReductionObj X)).rep h u) =
      ((upperRestriction n).obj X).rep h (upperEval X.rep z u) := by
  let k : EquivGroup Unit n 2 := (upperProjection n).groupHom h
  have hf : upperFibre (h • z) = k • upperFibre z := Subtype.ext (smul_Y h z.1 0)
  have hg : (groupIncl (ConfigPoint.g (h • z).1 0) : EquivGroup (GL (Fin n) ℂ) n 2) * sliceHom n k =
      h * groupIncl (ConfigPoint.g z.1 0) :=
    Prod.ext (inv_mul_cancel_right _ _) ((one_mul h.2).trans (mul_one h.2).symm)
  show X.rep (groupIncl (ConfigPoint.g (h • z).1 0)) (topCharacter n k • X.rep (sliceHom n k)
    (u.1 (k⁻¹ • upperFibre (h • z)))) =
      topCharacter n k • X.rep h (X.rep (groupIncl (ConfigPoint.g z.1 0)) (u.1 (upperFibre z)))
  rw [hf, inv_smul_smul, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, hg]

theorem isHomogeneous_upperEval :
    (upperSpace n).IsHomogeneous (upperPullbackObj (knorrerReductionObj X)).rep
      (upperPullbackObj (knorrerReductionObj X)).sign ((upperRestriction n).obj X).rep
      ((upperRestriction n).obj X).sign 0 (Forms.single ∅ (upperEval X.rep)) :=
  isHomogeneous_single_empty (upperEval_mem X.rational)
    (fun z u => by rw [zpow_zero, one_smul]; exact sign_upperEval z u)
    fun s z u => by rw [zpow_zero, one_smul]; exact upperEval_smul _ z u

theorem act_upperEval (m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n X.carrier) :
    (upperSpace n).act (upperPullbackObj (knorrerReductionObj X)).sign
      ((upperRestriction n).obj X).sign (Forms.single ∅ (upperEval X.rep)) (upperPull m) =
        evalForm X.rep m :=
  act_single_empty_of_even (knorrerReductionObj X).sign_sign sign_upperEval _

/-- The evaluation of the maps from the fibre, as a map of factorizations. -/
def upperCounit (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    upperPullbackObj ((knorrerReduction n).obj X) ⟶ (upperRestriction n).obj X where
  field := Forms.single ∅ (upperEval X.rep)
  homogeneous := isHomogeneous_upperEval
  comm := by
    let K := knorrerReductionObj X
    let N := (upperRestriction n).obj X
    refine EquivariantFactorization.comm_of_const (upperPullbackObj K).rational N.rational
      K.sign_sign N.sign_sign isHomogeneous_upperEval.regular isHomogeneous_upperEval.parity
      (upperPullbackObj K).homogeneous.parity N.homogeneous.parity
      fun (u : fibreMaps n X.carrier) => ?_
    obtain ⟨M, hM, hfix, h⟩ := exists_isSliceForm (X := X) u
    have ht : (upperPullbackObj K).total (Forms.single ∅ fun _ => u) =
        upperPull (K.total (Forms.single ∅ fun _ => u)) :=
      (congrArg (upperPullbackObj K).total (upperPull_const u).symm).trans
        (total_upperPull (const_mem_cochains u))
    refine (congrArg _ ht).trans ((act_upperEval _).trans ((evalForm_of_isSliceForm
      (h.total hM hfix) (mapRep_total hM hfix)).trans ((total_upperRestriction hM).symm.trans
        (congrArg N.total ?_))))
    exact (evalForm_of_isSliceForm h hfix).symm.trans ((act_upperEval _).symm.trans
      (congrArg _ (upperPull_const u)))

/-- A pulled back map, followed by the evaluation. -/
theorem actMap_comp_upperCounit (g : E ⟶ (knorrerReduction n).obj X)
    (m : Finset (Root n 2) → (reducedSpace n).Point → E.carrier) :
    actMap (upperPullbackMap g ≫ upperCounit X) (upperPull m) = evalForm X.rep (actMap g m) :=
  (actMap_comp _ _ _).trans (act_upperEval (actMap g m))

/-- The evaluation commutes with the total operators. -/
theorem total_evalForm {m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n X.carrier}
    (hm : m ∈ (reducedSpace n).cochains (fibreMaps n X.carrier)) :
    ((upperRestriction n).obj X).total (evalForm X.rep m) =
      evalForm X.rep ((knorrerReductionObj X).total m) :=
  (congrArg _ (act_upperEval _).symm).trans (((upperCounit X).comm _
    (upperPull_mem_cochains hm)).symm.trans ((congrArg _ (total_upperPull hm)).trans
      (act_upperEval _)))

/-- Maps from a pulled back factorization agree if they do so on pulled back constants. -/
theorem upperPullback_hom_ext
    {N : MixedFactorization (upperSpace n) fun z => potential n ((upperInclusion n).toFun z)}
    {f g : upperPullbackObj E ⟶ N}
    (h : ∀ w : E.carrier, actMap f (upperPull (Forms.single ∅ fun _ => w)) =
      actMap g (upperPull (Forms.single ∅ fun _ => w))) : f = g :=
  hom_ext_of_const fun (w : E.carrier) => (congrArg _ (upperPull_const w).symm).trans
    ((h w).trans (congrArg _ (upperPull_const w)))

/-- The evaluation is natural. -/
theorem upperCounit_naturality (f : X ⟶ Y) :
    upperPullbackMap ((knorrerReduction n).map f) ≫ upperCounit Y =
      upperCounit X ≫ (upperRestriction n).map f := by
  refine upperPullback_hom_ext fun (u : fibreMaps n X.carrier) => ?_
  obtain ⟨M, -, hfix, h⟩ := exists_isSliceForm (X := X) u
  refine (actMap_comp_upperCounit ((knorrerReduction n).map f) _).trans
    (Eq.trans ?_ (actMap_comp (upperCounit X) ((upperRestriction n).map f) _).symm)
  refine (evalForm_of_isSliceForm (h.actHomogeneous f.homogeneous)
    (mapRep_act f.homogeneous hfix)).trans ((actMap_upperRestriction_map f M).symm.trans
      (congrArg _ ?_))
  exact (evalForm_of_isSliceForm h hfix).symm.trans (act_upperEval _).symm

/-! ### Transposes -/

section Transpose

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- The values on the slice of a field on the upper space: a field on the reduced space with values
in the maps from the fibre. -/
def upperTranspose (f : (upperSpace n).Field W V)
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps (upperSpace n).ring V) :
    (reducedSpace n).Field W (fibreMaps n V) := fun T r =>
  (LinearMap.pi fun A => f T (upperSlice r A)).codRestrict (fibreMaps n V) fun w =>
    section_vec_mem_regularMaps
      (f := fun q : (reducedSpace n).Point × (sliceFibre n).Point => f T (upperSlice q.1 q.2) w)
      (comp_mem_regularMaps _ (fun _ => comp_upperSlice_mem) (hf T w)) r

/-- A transposed field acts on the slice as the field on the pulled back form. -/
theorem act_upperTranspose {f : (upperSpace n).Field W V}
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps (upperSpace n).ring V) (σ : W →ₗ[ℂ] W)
    (τ : V →ₗ[ℂ] V) (m : Finset (Root n 2) → (reducedSpace n).Point → W) (T : Finset (Root n 2))
    (r : (reducedSpace n).Point) (A : (sliceFibre n).Point) :
    ((reducedSpace n).act σ (fibreMap τ) (upperTranspose f hf) m T r).1 A =
      (upperSpace n).act σ τ f (upperPull m) T (upperSlice r A) := by
  have key : ∀ (k : ℕ) (U : Finset (Root n 2)) (w : W),
      ((conjParity σ (fibreMap τ) ^ k) (upperTranspose f hf U r) w).1 A =
        (conjParity σ τ ^ k) (f U (upperSlice r A)) w := by
    intro k U
    induction k with
    | zero => exact fun w => rfl
    | succ k ih =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
        conjParity_apply, ← ih]
      rfl
  simp only [BorelSpace.act, Forms.mul, Submodule.coe_sum, Finset.sum_apply, upperPull]
  refine Finset.sum_congr rfl fun U _ => ?_
  show Forms.shuffle U (T \ U) • ((_ : fibreMaps n V).1 A) = _
  rw [LinearMap.id_apply, key, upperProjection_upperSlice]
  rfl

end Transpose

variable {p : ℤ} {f : (upperSpace n).Field E.carrier X.carrier}

theorem isHomogeneous_upperTranspose
    (hf : (upperSpace n).IsHomogeneous (upperPullbackObj E).rep (upperPullbackObj E).sign
      ((upperRestriction n).obj X).rep ((upperRestriction n).obj X).sign p f) :
    (reducedSpace n).IsHomogeneous E.rep E.sign (knorrerReductionObj X).rep
      (knorrerReductionObj X).sign p (upperTranspose f hf.regular) where
  regular T w := codRestrict_mem_regularMaps (f := fun r A => f T (upperSlice r A) w)
    (curry_vec_mem_regularMaps
      (f := fun q : (reducedSpace n).Point × (sliceFibre n).Point => f T (upperSlice q.1 q.2) w)
      (comp_mem_regularMaps _ (fun _ => comp_upperSlice_mem) (hf.regular T w))) _
  parity T r w := Subtype.ext (funext fun A => hf.parity T (upperSlice r A) w)
  equivariant s T r w := Subtype.ext (funext fun A => by
    have e : upperSlice (strongIncl Unit n 2 s • r) A =
        strongIncl (GL (Fin n) ℂ) n 2 (sliceStrong n s) •
          upperSlice r ((strongIncl Unit n 2 s)⁻¹ • A) := Subtype.ext (by
      refine Eq.trans ?_ (slicePoint_smul (strongIncl Unit n 2 s) r _)
      rw [smul_inv_smul]
      rfl)
    have k := hf.equivariant (sliceStrong n s) T (upperSlice r ((strongIncl Unit n 2 s)⁻¹ • A)) w
    rw [← e, monomialWeight_sliceStrong] at k
    exact k)

/-- The evaluation of a transposed field is the field. -/
theorem evalForm_act_upperTranspose
    (hf : (upperSpace n).IsHomogeneous (upperPullbackObj E).rep (upperPullbackObj E).sign
      ((upperRestriction n).obj X).rep ((upperRestriction n).obj X).sign p f)
    (m : Finset (Root n 2) → (reducedSpace n).Point → E.carrier) :
    evalForm X.rep ((reducedSpace n).act E.sign (knorrerReductionObj X).sign
      (upperTranspose f hf.regular) m) =
        (upperSpace n).act (upperPullbackObj E).sign ((upperRestriction n).obj X).sign f
          (upperPull m) := by
  funext T z
  refine upperEval_eq
    (act_upperTranspose (W := E.carrier) hf.regular E.sign (twistedSign X) m T _ _) fun g => ?_
  have hm : (upperSpace n).formRep ((upperProjection n).pullRep E.rep) (g, 1, 1) (upperPull m) =
      upperPull m := by
    funext T z
    rw [formRep_groupIncl, mapRep_apply]
    show E.rep 1 (m T ((upperProjection n).toFun ((groupIncl g)⁻¹ • z))) = _
    rw [(upperProjection n).toFun_smul, map_one]
    exact congrArg (m T) (one_smul (EquivGroup Unit n 2) _)
  have e := congrFun ((act_formRep (g, 1, 1) E.sign_sign hf (upperPull m)).symm.trans
    (congrArg ((upperSpace n).act E.sign ((upperRestriction n).obj X).sign f) hm)) T
  rw [Pi.smul_apply, formRep_groupIncl, Prod.snd_one, Units.val_one, one_zpow, one_smul] at e
  refine Eq.trans (funext fun z => ?_) e
  show X.rep (groupIncl g) _ = topCharacter n 1 • X.rep (groupIncl g) _
  rw [map_one, one_smul]
  rfl

/-- The transpose of a map of factorizations. -/
def upperTransposeHom (f : upperPullbackObj E ⟶ (upperRestriction n).obj X) :
    E ⟶ (knorrerReduction n).obj X where
  field := upperTranspose f.field f.homogeneous.regular
  homogeneous := isHomogeneous_upperTranspose f.homogeneous
  comm m hm := evalForm_injective X.rep <| by
    have hf := evalForm_act_upperTranspose f.homogeneous
    refine (hf _).trans (Eq.trans ?_ (total_evalForm (act_mem_cochains
      (isHomogeneous_upperTranspose f.homogeneous).regular hm)))
    exact (congrArg _ (total_upperPull hm).symm).trans ((f.comm _ (upperPull_mem_cochains hm)).trans
      (congrArg ((upperRestriction n).obj X).total (hf m).symm))

/-- Homotopic maps have homotopic transposes. -/
theorem homotopic_upperTransposeHom {f g : upperPullbackObj E ⟶ (upperRestriction n).obj X}
    (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (upperTransposeHom f) (upperTransposeHom g) := by
  obtain ⟨k, hk, e⟩ := h
  have hfg := f.homogeneous.add g.homogeneous.neg
  rw [← sub_eq_add_neg] at hfg
  have hk' := isHomogeneous_upperTranspose hk
  refine ⟨upperTranspose k hk.regular, hk', fun m hm => evalForm_injective X.rep ?_⟩
  have h₁ := (congrArg ((upperRestriction n).obj X).total
    (evalForm_act_upperTranspose hk m).symm).trans
      (total_evalForm (act_mem_cochains hk'.regular hm))
  have h₂ := (congrArg ((upperSpace n).act (upperPullbackObj E).sign
    ((upperRestriction n).obj X).sign k) (total_upperPull hm)).trans
      (evalForm_act_upperTranspose hk (E.total m)).symm
  refine (evalForm_act_upperTranspose hfg m).trans ((e _ (upperPull_mem_cochains hm)).trans ?_)
  exact funext fun T => funext fun z => (congrArg₂ (Add.add (α := X.carrier))
    (congrFun (congrFun h₁ T) z) (congrFun (congrFun h₂ T) z)).trans
      (map_add (upperEval X.rep z) _ _).symm

theorem upperPullbackMap_upperTransposeHom (f : upperPullbackObj E ⟶ (upperRestriction n).obj X) :
    upperPullbackMap (upperTransposeHom f) ≫ upperCounit X = f :=
  upperPullback_hom_ext fun _ => (actMap_comp_upperCounit (upperTransposeHom f) _).trans
    (evalForm_act_upperTranspose f.homogeneous _)

theorem upperTransposeHom_upperPullbackMap (g : E ⟶ (knorrerReduction n).obj X) :
    upperTransposeHom (upperPullbackMap g ≫ upperCounit X) = g :=
  hom_ext_of_const fun _ => evalForm_injective X.rep <|
    (evalForm_act_upperTranspose (upperPullbackMap g ≫ upperCounit X).homogeneous _).trans
      (actMap_comp_upperCounit g _)

/-! ### The adjunction -/

variable (n)

/-- The twisted restriction on the homotopy categories. -/
def upperRestrictionHomotopy :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      LargeHomotopyCategory (split := false) (upperSpace n)
        fun z => potential n ((upperInclusion n).toFun z) :=
  (upperInclusion n).pullbackHomotopy ⋙
    characterTwistHomotopy (normalCharacter n) normalCharacter_mem ⋙
      shiftParityHomotopy (Module.finrank ℂ (strictUpper n))

/-- The Knörrer reduction on the homotopy categories. -/
def knorrerReductionHomotopy :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      LargeHomotopyCategory (split := false) (reducedSpace n) fun r => -reducedPotential n r :=
  CategoryTheory.Quotient.lift _ (knorrerReduction n ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_knorrerReduction h)

/-- The evaluation on the homotopy categories. -/
def upperCounitHomotopy :
    knorrerReductionHomotopy n ⋙ upperPullback n ⟶ upperRestrictionHomotopy n :=
  CategoryTheory.Quotient.natTransLift _
    { app := fun X => (CategoryTheory.Quotient.functor _).map (upperCounit X)
      naturality := fun _ _ f => ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
        ((congrArg _ (upperCounit_naturality f)).trans
          ((CategoryTheory.Quotient.functor _).map_comp _ _)) }

variable {n}

/-- Every map from a pulled back factorization factors through the evaluation in one way. -/
theorem bijective_upperCounitHomotopy
    (E : LargeHomotopyCategory (split := false) (reducedSpace n) fun r => -reducedPotential n r)
    (X : LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) :
    Function.Bijective fun g : E ⟶ (knorrerReductionHomotopy n).obj X =>
      (upperPullback n).map g ≫ (upperCounitHomotopy n).app X := by
  obtain ⟨E⟩ := E
  obtain ⟨X⟩ := X
  have hc := fun g : E ⟶ (knorrerReduction n).obj X =>
    (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map_comp
      (upperPullbackMap g) (upperCounit X)
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    obtain ⟨g', rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g'
    have h' := homotopic_upperTransposeHom ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1
      ((hc g).trans (h.trans (hc g').symm)))
    rw [upperTransposeHom_upperPullbackMap, upperTransposeHom_upperPullbackMap] at h'
    exact CategoryTheory.Quotient.sound _ h'
  · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    exact ⟨(CategoryTheory.Quotient.functor _).map (upperTransposeHom f),
      (hc _).symm.trans (congrArg _ (upperPullbackMap_upperTransposeHom f))⟩

/-- If the twisted restriction to the upper space has a left adjoint, then the Knörrer reduction is
right adjoint to the pullback to the upper space followed by that left adjoint. -/
def knorrerAdjunction
    {R : LargeHomotopyCategory (upperSpace n)
        (fun z => potential n ((upperInclusion n).toFun z)) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : R ⊣ upperRestrictionHomotopy n) : upperPullback n ⋙ R ⊣ knorrerReductionHomotopy n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun E X => (adj.homEquiv _ _).trans
        (Equiv.ofBijective _ (bijective_upperCounitHomotopy E X)).symm
      homEquiv_naturality_left_symm := fun f g =>
        (congrArg (adj.homEquiv _ _).symm ((congrArg (· ≫ _) ((upperPullback n).map_comp f g)).trans
          (Category.assoc _ _ _))).trans (adj.homEquiv_naturality_left_symm _ _)
      homEquiv_naturality_right := fun {E X X'} f g => by
        let e := fun X => Equiv.ofBijective _ (bijective_upperCounitHomotopy E X)
        have h : (upperPullback n).map ((e X).symm (adj.homEquiv _ _ f)) ≫
            (upperCounitHomotopy n).app X = adj.homEquiv _ _ f := (e X).apply_symm_apply _
        refine (e X').symm_apply_eq.2 ((adj.homEquiv_naturality_right f g).trans ?_)
        rw [← h, Category.assoc, ← (upperCounitHomotopy n).naturality g, Functor.comp_map,
          ← Category.assoc, ← Functor.map_comp]
        rfl }

end FurtherTheory
