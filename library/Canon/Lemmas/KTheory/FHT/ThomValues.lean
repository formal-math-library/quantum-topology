/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.OnePointSections
import Canon.Lemmas.KTheory.FHT.Product
import Canon.Lemmas.KTheory.PairingSections
import Canon.Lemmas.KTheory.Sections.Product
import Canon.Lemmas.KTheory.Spinors.ThomSymbol

/-!
# The algebra of a Thom homomorphism as functions of the fibre coordinate

For a twisting pulled back to `Y` and a representation `V` the algebra of products of the
pairing with no twisting over `V` maps to the functions on the one-point compactification of `V`
with values in the sections over `Y` with a unit adjoined: a section over `Y` becomes a constant
function, a function on `V` a scalar one, and a section over `Y × V` is read on the slices.

## Main results

* `KTheory.CompactOperatorBundle.thomValues`: the map.
* `KTheory.CompactOperatorBundle.thomValues_left`, `thomValues_right`: its values on the two
  factors.
-/

noncomputable section

open Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory.CompactOperatorBundle

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

/-- A subalgebra contains the sums of its elements with scalars. -/
theorem algebraMap_add_mem {A : Type*} [Semiring A] [Algebra ℂ A] {C : Subalgebra ℂ A} {x : A}
    (hx : x ∈ C) (z : ℂ) : algebraMap ℂ A z + x ∈ C :=
  add_mem (Subalgebra.algebraMap_mem _ _) hx

section Base

variable (σ : CompactOperatorBundle G Y H P)

/-- The value at a frame of a section with a unit adjoined. -/
def unitValue (p : P) : Unitization ℂ σ.Sections →ₐ[ℂ] (H →L[ℂ] H) :=
  Unitization.lift
    { toFun := fun s => s p
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

/-- The scalar part and the values of a section with a unit adjoined. -/
def scalarAndValues :
    WithLp 1 (Unitization ℂ σ.Sections) →ₐ[ℂ] ℂ × (P → H →L[ℂ] H) :=
  ((Unitization.fstHom ℂ σ.Sections).prod (AlgHom.pi fun p => σ.unitValue p)).comp
    (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := σ.Sections) ℂ).toAlgHom

/-- The scalar part and the values of an element. -/
theorem scalarAndValues_apply (r : WithLp 1 (Unitization ℂ σ.Sections)) :
    σ.scalarAndValues r = ((WithLp.ofLp r).fst,
      fun p => (WithLp.ofLp r).fst • (1 : H →L[ℂ] H) + (WithLp.ofLp r).snd p) := by
  refine Prod.ext rfl (funext fun p => ?_)
  change σ.unitValue p (WithLp.ofLp r) = _
  rw [unitValue, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- An element is determined by its scalar part and its values. -/
theorem scalarAndValues_injective : Function.Injective σ.scalarAndValues := by
  intro r r' h
  rw [scalarAndValues_apply, scalarAndValues_apply, Prod.ext_iff] at h
  refine WithLp.ofLp_injective 1 (Unitization.ext h.1 (Sections.ext fun p => ?_))
  have hp := congrFun h.2 p
  rwa [show (WithLp.ofLp r).fst = (WithLp.ofLp r').fst from h.1, add_right_inj] at hp

/-- The sections as elements of the normed algebra of sections. -/
def sectionsOf : σ.sectionAlgebra →ₙₐ[ℂ] σ.Sections where
  toFun s := Sections.mk s.1 s.2
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- A section with a unit adjoined, in the normed algebra. -/
def toNormed : Unitization ℂ σ.sectionAlgebra →ₐ[ℂ] WithLp 1 (Unitization ℂ σ.Sections) :=
  (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := σ.Sections) ℂ).symm.toAlgHom.comp
    (Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ σ.Sections).comp σ.sectionsOf))

/-- The parts of a section with a unit adjoined in the normed algebra. -/
theorem ofLp_toNormed (a : Unitization ℂ σ.sectionAlgebra) :
    WithLp.ofLp (σ.toNormed a) =
      Unitization.inl a.fst + Unitization.inr (σ.sectionsOf a.snd) := by
  simp [toNormed, Unitization.lift_apply, Unitization.algebraMap_eq_inl]

/-- The scalar part and the values of a section with a unit adjoined. -/
theorem scalarAndValues_toNormed (a : Unitization ℂ σ.sectionAlgebra) :
    σ.scalarAndValues (σ.toNormed a) =
      (a.fst, fun p => a.fst • (1 : H →L[ℂ] H) + a.snd.1 p) := by
  rw [scalarAndValues_apply, ofLp_toNormed]
  simp [sectionsOf]
  rfl

end Base

variable (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X) {V : Type*}
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]

/-- The frame over a point of `Y` and a point of `V`, as a frame over the pair. -/
def sliceFrame (q : τ.PullbackFrames f × V) : τ.PullbackFrames (compFst (V := V) f) :=
  (τ.scalarPairing f).frame q.1 (unitFrame G q.2)

/-- The frames over the pairs are a map of twistings. -/
theorem isBundleMap_sliceFrame :
    IsBundleMap ((τ.pullback f).prodSpace V) (τ.pullback (compFst (V := V) f)) id
      (τ.sliceFrame f (V := V)) where
  continuous_map := (τ.scalarPairing f).continuous_frame.comp
    (continuous_fst.prodMk (continuous_unitFrame.comp continuous_snd))
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := by
    rw [sliceFrame, sliceFrame, ← (τ.scalarPairing f).frame_smul,
      show g • unitFrame G q.2 = unitFrame G (g • q.2) from smul_trivialTwisting g _]
    rfl

section Ambient

variable (V)

/-- The values at a point of the compactification of an element of the ambient algebra of the
pairing with no twisting over `V`. -/
def ambientValue (z : OnePoint V) :
    Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ) →ₐ[ℂ]
      ℂ × (τ.PullbackFrames f → H →L[ℂ] H) :=
  z.elim
    ((scalarAndValues (τ.pullback f)).comp
      ((toNormed (τ.pullback f)).comp (AlgHom.fst ℂ _ _)))
    fun v =>
      (((trivialTwisting G V ℂ).valueAt (unitFrame G v)).comp
          ((AlgHom.fst ℂ _ _).comp (AlgHom.snd ℂ _ _))).prod
        (AlgHom.pi fun p =>
          ((Pi.evalAlgHom ℂ (fun _ : (trivialProjectiveRep G ℂ).Frames V => H →L[ℂ] H)
              (unitFrame G v)).comp
            (Pi.evalAlgHom ℂ _ p)).comp ((AlgHom.snd ℂ _ _).comp (AlgHom.snd ℂ _ _)))

/-- The values at a finite point. -/
theorem ambientValue_coe (v : V)
    (x : Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ)) :
    τ.ambientValue f V (v : OnePoint V) x =
      ((trivialTwisting G V ℂ).valueAt (unitFrame G v) x.2.1,
        fun p => x.2.2 p (unitFrame G v)) := rfl

/-- The values at infinity. -/
theorem ambientValue_infty
    (x : Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ)) :
    τ.ambientValue f V (∞ : OnePoint V) x =
      (x.1.fst, fun p => x.1.fst • (1 : H →L[ℂ] H) + x.1.snd.1 p) :=
  (τ.pullback f).scalarAndValues_toNormed x.1

/-- The values at all points of an element of the ambient algebra. -/
def ambientValues :
    Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ) →ₐ[ℂ]
      (OnePoint V → ℂ × (τ.PullbackFrames f → H →L[ℂ] H)) :=
  AlgHom.pi fun z => τ.ambientValue f V z

/-- The values of the family are the values at the points. -/
theorem ambientValues_apply (x : Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ))
    (z : OnePoint V) : τ.ambientValues f V x z = τ.ambientValue f V z x := rfl

/-- The scalar parts and values of a function on the compactification. -/
def functionValues :
    C(OnePoint V, WithLp 1 (Unitization ℂ (τ.pullback f).Sections)) →ₐ[ℂ]
      (OnePoint V → ℂ × (τ.PullbackFrames f → H →L[ℂ] H)) :=
  AlgHom.pi fun z => (scalarAndValues (τ.pullback f)).comp (evalHom z)

omit [MulAction G V] [ContinuousSMul G V] in
/-- A function is determined by its scalar parts and values. -/
theorem functionValues_injective : Function.Injective (τ.functionValues f V) := fun _ _ h =>
  ContinuousMap.ext fun z => scalarAndValues_injective _ (congrFun h z)

variable [T2Space V]

omit [T2Space V] in
/-- The values of a section over `Y` form a constant function. -/
theorem ambientValue_left (a : Unitization ℂ (τ.pullback f).sectionAlgebra) (z : OnePoint V) :
    τ.ambientValue f V z ((τ.scalarPairing f).commutingMaps.left a).1 =
      scalarAndValues (τ.pullback f) (toNormed (τ.pullback f) a) := by
  rw [scalarAndValues_toNormed]
  induction z using OnePoint.rec with
  | infty => rw [ambientValue_infty, Pairing.commutingMaps_left_fst]
  | coe v =>
    rw [ambientValue_coe, Pairing.commutingMaps_left_snd]
    exact Prod.ext (AlgHom.commutes _ _) (funext fun p =>
      (Pairing.commutingMaps_left_value _ a p (unitFrame G v)).trans
        (congrArg (· + _) (Algebra.algebraMap_eq_smul_one _)))

/-- The values of a function on `V` form a scalar function. -/
theorem ambientValue_right (b : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra)
    (z : OnePoint V) :
    τ.ambientValue f V z ((τ.scalarPairing f).commutingMaps.right b).1 =
      algebraMap ℂ (ℂ × (τ.PullbackFrames f → H →L[ℂ] H)) (scalarValues G V b z) := by
  induction z using OnePoint.rec with
  | infty =>
    rw [ambientValue_infty, Pairing.commutingMaps_right_fst, scalarValues_infty]
    rw [Unitization.algebraMap_eq_inl, Unitization.fst_inl, Unitization.snd_inl]
    exact Prod.ext rfl (funext fun p =>
      (add_zero _).trans (Algebra.algebraMap_eq_smul_one _).symm)
  | coe v =>
    rw [ambientValue_coe, Pairing.commutingMaps_right_snd]
    exact Prod.ext rfl (funext fun p =>
      (Pairing.commutingMaps_right_value _ b p (unitFrame G v)).trans
        ((map_add (algebraMap ℂ (H →L[ℂ] H)) _ _).symm.trans
          (congrArg (algebraMap ℂ (H →L[ℂ] H)) (valueAt_apply _ _ b).symm)))

/-- The slices of a section over the pairs. -/
def sliceValues (t : (τ.pullback (compFst (V := V) f)).sectionAlgebra) :
    C(OnePoint V, WithLp 1 (Unitization ℂ (τ.pullback f).Sections)) :=
  AlgAction.extendHom V ((τ.pullback f).curry V
    ((τ.isBundleMap_sliceFrame f).pullback isProperMap_id (Sections.mk t.1 t.2)))

/-- The values of a section over the pairs form the function of its slices. -/
theorem ambientValue_ofTarget (t : (τ.pullback (compFst (V := V) f)).sectionAlgebra)
    (z : OnePoint V) :
    τ.ambientValue f V z ((τ.scalarPairing f).ofTarget t) =
      scalarAndValues (τ.pullback f) (τ.sliceValues f V t z) := by
  rw [scalarAndValues_apply]
  induction z using OnePoint.rec with
  | infty => simp [ambientValue_infty, sliceValues, AlgAction.extendHom, Pairing.ofTarget]
  | coe v =>
    simp [ambientValue_coe, sliceValues, AlgAction.extendHom, Pairing.ofTarget, sliceFrame]
    rfl

/-- The values of a section over the pairs form a continuous function. -/
theorem ambientValues_ofTarget_mem (t : (τ.pullback (compFst (V := V) f)).sectionAlgebra) :
    τ.ambientValues f V ((τ.scalarPairing f).ofTarget t) ∈ (τ.functionValues f V).range :=
  ⟨τ.sliceValues f V t, funext fun z => (τ.ambientValue_ofTarget f V t z).symm⟩

/-- The values of an element of the algebra of products form a continuous function. -/
theorem ambientValue_mem_range
    {x : Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ)}
    (hx : x ∈ (τ.scalarPairing f).productAlgebra) :
    τ.ambientValues f V x ∈ (τ.functionValues f V).range := by
  refine (Subalgebra.mem_comap _ _ _).1 (Pairing.productAlgebra_le _
    (D := (τ.functionValues f V).range.comap (τ.ambientValues f V)) (fun a => ?_) (fun b => ?_)
    (fun t => ?_) hx)
  · exact ⟨constAlgHom (toNormed (τ.pullback f) a),
      funext fun z => (τ.ambientValue_left f V a z).symm⟩
  · exact ⟨scalarFun _ V (scalarValues G V b), funext fun z =>
      ((τ.pullback f).scalarAndValues.commutes _).trans (τ.ambientValue_right f V b z).symm⟩
  · rw [Pairing.coe_targetMap]
    exact algebraMap_add_mem
      (Subalgebra.mem_comap _ _ _ |>.2 (τ.ambientValues_ofTarget_mem f V t.snd)) _

/-- The algebra of products as functions on the compactification of `V` with values in the
sections over `Y` with a unit adjoined. -/
def thomValues :
    (τ.scalarPairing f (V := V)).productAlgebra →ₐ[ℂ]
      C(OnePoint V, WithLp 1 (Unitization ℂ (τ.pullback f).Sections)) :=
  (AlgEquiv.ofInjective _ (τ.functionValues_injective f V)).symm.toAlgHom.comp
    (((τ.ambientValues f V).comp
      (τ.scalarPairing f (V := V)).productAlgebra.val).codRestrict _
        fun x => τ.ambientValue_mem_range f V (x := x.1) x.2)

/-- The scalar parts and values of an image. -/
theorem scalarAndValues_thomValues (x : (τ.scalarPairing f (V := V)).productAlgebra)
    (z : OnePoint V) :
    scalarAndValues (τ.pullback f) (τ.thomValues f V x z) = τ.ambientValue f V z x.1 :=
  congrFun (congrArg Subtype.val ((AlgEquiv.ofInjective _
    (τ.functionValues_injective f V)).apply_symm_apply _)) z

/-- A section over `Y` becomes a constant function. -/
theorem thomValues_left (a : Unitization ℂ (τ.pullback f).sectionAlgebra) :
    τ.thomValues f V ((τ.scalarPairing f).commutingMaps.left a) =
      constAlgHom (toNormed (τ.pullback f) a) := by
  exact τ.functionValues_injective f V (funext fun z =>
    (τ.scalarAndValues_thomValues f V _ z).trans (τ.ambientValue_left f V a z))

/-- A function on `V` becomes a scalar function. -/
theorem thomValues_right (b : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    τ.thomValues f V ((τ.scalarPairing f).commutingMaps.right b) =
      scalarFun _ V (scalarValues G V b) := by
  exact τ.functionValues_injective f V (funext fun z =>
    (τ.scalarAndValues_thomValues f V _ z).trans ((τ.ambientValue_right f V b z).trans
      ((τ.pullback f).scalarAndValues.commutes _).symm))

end Ambient

section Action

variable [IsTopologicalGroup G] [CompactSpace G] (V) [T2Space V]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space V] in
/-- The values at a finite point of a translated element. -/
theorem ambientValue_coe_action (g : G) (v : V)
    (x : Pairing.Ambient H (τ.pullback f) (trivialTwisting G V ℂ)) :
    τ.ambientValue f V (v : OnePoint V) (Pairing.ambientAction H _ _ g x) =
      ((τ.ambientValue f V ((g⁻¹ • v : V) : OnePoint V) x).1,
        fun p => (τ.ambientValue f V ((g⁻¹ • v : V) : OnePoint V) x).2 (g⁻¹ • p)) := by
  have h : g⁻¹ • unitFrame G v = unitFrame G (g⁻¹ • v) := smul_trivialTwisting g⁻¹ _
  rw [ambientValue_coe, ambientValue_coe]
  refine Prod.ext ?_ (funext fun p => congrArg (x.2.2 (g⁻¹ • p)) h)
  simp [valueAt_apply, Pairing.ambientAction, action, translate, h, Unitization.algebraMap_eq_inl]

/-- The map commutes with the actions. -/
theorem thomValues_action (g : G) (x : (τ.scalarPairing f (V := V)).productAlgebra) :
    τ.thomValues f V ((τ.scalarPairing f).productAction g x) =
      onePointAction V (τ.pullback f).sectionsAction.l1Action
        (τ.pullback f).sectionsAction.continuous_l1Action g (τ.thomValues f V x) := by
  refine τ.functionValues_injective f V (funext fun z => ?_)
  change scalarAndValues (τ.pullback f) (τ.thomValues f V _ z) = scalarAndValues _ _
  have hact : ∀ r, scalarAndValues (τ.pullback f) ((τ.pullback f).sectionsAction.l1Action g r) =
      ((scalarAndValues (τ.pullback f) r).1,
        fun p => (scalarAndValues (τ.pullback f) r).2 (g⁻¹ • p)) := fun r => by
    refine Prod.ext ?_ (funext fun p => ?_) <;>
      simp [scalarAndValues_apply, AlgAction.unitAction_apply, sectionsAction]
  refine (τ.scalarAndValues_thomValues f V _ z).trans ?_
  change _ = scalarAndValues _ ((τ.pullback f).sectionsAction.l1Action g
    (τ.thomValues f V x (onePointTranslation V g⁻¹ z)))
  rw [hact, scalarAndValues_thomValues]
  induction z using OnePoint.rec with
  | infty =>
    rw [onePointTranslation_infty, ambientValue_infty, ambientValue_infty]
    refine Prod.ext ?_ (funext fun p => ?_) <;>
      simp [Pairing.productAction, Pairing.ambientAction, action, translate,
        Unitization.algebraMap_eq_inl]
  | coe v => exact τ.ambientValue_coe_action f V g v x.1

end Action

end KTheory.CompactOperatorBundle

end
