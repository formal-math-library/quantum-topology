/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.DifferenceBlock
import Canon.Lemmas.KTheory.Banach.RelativeClass
import Canon.Lemmas.KTheory.NonUnitalMap
import Canon.Lemmas.KTheory.SplitAugmentation
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits

/-!
# Classes over an algebra with unit as classes over an algebra without unit

An equivariant map of an algebra with unit to an algebra without one, which need not keep units,
takes the classes of idempotent matrices to classes of rank zero.
-/

noncomputable section

open Matrix

namespace KTheory.AlgAction

variable {G R S A B : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
  [Semiring S] [Algebra ℂ S] [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] {σ : G →* (R →ₐ[ℂ] R)} {υ : G →* (S →ₐ[ℂ] S)} {α : AlgAction G A}
  {β : AlgAction G B}

variable (G A) in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The trivial action. -/
def trivialAction : AlgAction G A where
  toFun _ := NonUnitalAlgHom.id ℂ A
  map_one _ := rfl
  map_mul _ _ _ := rfl
  continuous := continuous_snd

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- All maps are equivariant for trivial actions. -/
theorem apply_trivialAction (f : R →ₙₐ[ℂ] A) (g : G) (r : R) :
    f ((1 : G →* (R →ₐ[ℂ] R)) g r) = (trivialAction G A).toFun g (f r) := rfl

/-- An equivariant map to an algebra without unit, followed by the inclusion in the algebra with a
unit adjoined. -/
theorem inr_unitAction (f : R →ₙₐ[ℂ] A) (hf : ∀ g r, f (σ g r) = α.toFun g (f r)) (g : G) (r : R) :
    (Unitization.inrNonUnitalAlgHom ℂ A).comp f (σ g r) =
      α.unitAction g ((Unitization.inrNonUnitalAlgHom ℂ A).comp f r) := by
  ext <;> simp [unitAction_apply, hf]

/-- **The classes over an algebra with unit as classes of rank zero** over an algebra without. -/
def ofUnital (f : R →ₙₐ[ℂ] A) (hf : ∀ g r, f (σ g r) = α.toFun g (f r)) : equivariantK0 σ →+ α.k0 :=
  (equivariantK0.mapNonUnital _ (inr_unitAction f hf)).codRestrict α.k0 fun u => by
    have h : α.augmentation.comp (equivariantK0.mapNonUnital _ (inr_unitAction f hf)) = 0 :=
      equivariantK0.hom_ext fun P => by
        rw [AddMonoidHom.comp_apply, equivariantK0.mapNonUnital_of, augmentation,
          equivariantK0.map_of, AddMonoidHom.zero_apply]
        refine equivariantK0.of_eq_zero_of_matrix_eq_zero _ ?_
        ext i j
        exact Unitization.fst_inr ℂ (f (P.matrix i j))
    exact DFunLike.congr_fun h u

/-- The value on the class of an idempotent matrix. -/
theorem coe_ofUnital_of (f : R →ₙₐ[ℂ] A) (hf : ∀ g r, f (σ g r) = α.toFun g (f r))
    (P : EquivariantIdempotent σ) :
    (ofUnital f hf (equivariantK0.of P) : equivariantK0 α.unitAction) =
      equivariantK0.of (P.mapNonUnital _ (inr_unitAction f hf)) :=
  equivariantK0.mapNonUnital_of _ _ P

/-- The image under an equivariant map. -/
theorem k0Map_ofUnital (f : R →ₙₐ[ℂ] A) (hf : ∀ g r, f (σ g r) = α.toFun g (f r)) (q : A →ₙₐ[ℂ] B)
    (hq : α.IsEquivariant β q) (f' : R →ₙₐ[ℂ] B) (hf' : ∀ g r, f' (σ g r) = β.toFun g (f' r))
    (h : ∀ r, q (f r) = f' r) (u : equivariantK0 σ) :
    k0Map q hq (ofUnital f hf u) = ofUnital f' hf' u := by
  refine DFunLike.congr_fun (equivariantK0.hom_ext (φ := (k0Map q hq).comp (ofUnital f hf))
    (ψ := ofUnital f' hf') fun P => Subtype.ext ?_) u
  rw [AddMonoidHom.comp_apply, coe_k0Map, coe_ofUnital_of, coe_ofUnital_of, unitK0Map_of]
  refine congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun i j => ?_))
  change unitMap q (f (P.matrix i j) : Unitization ℂ A) = (f' (P.matrix i j) : Unitization ℂ B)
  ext <;> simp [h]

/-- The classes that come from another algebra with unit. -/
theorem ofUnital_map (f : R →ₙₐ[ℂ] A) (hf : ∀ g r, f (σ g r) = α.toFun g (f r)) (q : S →ₐ[ℂ] R)
    (hq : ∀ g r, q (υ g r) = σ g (q r)) (f' : S →ₙₐ[ℂ] A)
    (hf' : ∀ g r, f' (υ g r) = α.toFun g (f' r)) (h : ∀ r, f (q r) = f' r) (u : equivariantK0 υ) :
    ofUnital f hf (equivariantK0.map q hq u) = ofUnital f' hf' u := by
  refine DFunLike.congr_fun (equivariantK0.hom_ext
    (φ := (ofUnital f hf).comp (equivariantK0.map q hq)) (ψ := ofUnital f' hf')
    fun P => Subtype.ext ?_) u
  rw [AddMonoidHom.comp_apply, equivariantK0.map_of, coe_ofUnital_of, coe_ofUnital_of]
  refine congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun i j => ?_))
  change (f (q (P.matrix i j)) : Unitization ℂ A) = (f' (P.matrix i j) : Unitization ℂ A)
  rw [h]

/-- The multiples of an idempotent. -/
def smulHom (p : A) (hp : p * p = p) : ℂ →ₙₐ[ℂ] A where
  toFun z := z • p
  map_smul' m z := by simp [mul_smul]
  map_zero' := zero_smul ℂ p
  map_add' z w := add_smul z w p
  map_mul' z w := by rw [smul_mul_smul_comm, hp]

@[simp]
theorem smulHom_apply (p : A) (hp : p * p = p) (z : ℂ) : smulHom p hp z = z • p := rfl

omit [TopologicalSpace G] in
/-- For trivial actions every matrix intertwines trivial representations. -/
theorem intertwines_one_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hσ : ∀ g r, σ g r = r) (M : Matrix κ ι R) :
    Intertwines σ (1 : G →* Matrix κ κ ℂ) (1 : G →* Matrix ι ι ℂ) M := fun g => by
  simp [Matrix.map_one _ (map_zero (algebraMap ℂ R)) (map_one (algebraMap ℂ R)),
    show M.map (σ g) = M from Matrix.ext fun i j => hσ g _]

/-- The class of an idempotent matrix with trivial representation. -/
theorem coe_ofUnital_idemClass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : R →ₙₐ[ℂ] A) (hf : ∀ g r, f (σ g r) = α.toFun g (f r)) {e : Matrix κ κ R}
    (he : IsIdempotentElem e) (heq : Intertwines σ (1 : G →* Matrix κ κ ℂ) 1 e)
    (he' : IsIdempotentElem (e.map fun r => (f r : Unitization ℂ A)))
    (heq' : Intertwines α.unitAction (1 : G →* Matrix κ κ ℂ) 1
      (e.map fun r => (f r : Unitization ℂ A))) :
    (ofUnital f hf (idemClass σ (1 : G →* Matrix κ κ ℂ) continuous_const e he heq) :
        equivariantK0 α.unitAction) =
      idemClass α.unitAction (1 : G →* Matrix κ κ ℂ) continuous_const _ he' heq' := by
  refine (coe_ofUnital_of f hf _).trans ?_
  exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun i j => rfl))

/-- **An idempotent that is a product** `∑ X j Y j`, with `Y j X k` the entries of an idempotent
matrix over an algebra with unit, has the class of this matrix. -/
theorem ofUnital_idemClass_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (hα : ∀ g a, α.toFun g a = a)
    (hσ : ∀ g r, σ g r = r) (f : R →ₙₐ[ℂ] A) {e : Matrix κ κ R} (he : IsIdempotentElem e)
    {p : A} (hp : p * p = p) (X Y : κ → A) (hXY : ∑ j, X j * Y j = p)
    (hYX : ∀ j k, Y j * X k = f (e j k)) :
    ofUnital (α := α) f (fun g r => by rw [hσ, hα])
        (idemClass σ (1 : G →* Matrix κ κ ℂ) continuous_const e he (intertwines_one_one hσ e)) =
      ofUnital (α := α) (smulHom p hp) (fun g r => by rw [hα]; rfl) (repOne G) := by
  have hu : ∀ g r, α.unitAction g r = r := fun g r => by
    ext <;> simp [unitAction_apply, hα]
  let I := Unitization.inrNonUnitalAlgHom ℂ A
  have hI : ∀ {ι : Type _} [Fintype ι] (a b : ι → A), ∑ j, I (a j) * I (b j) = I (∑ j, a j * b j) :=
    fun a b => by simp only [map_sum, map_mul]
  have h₁ : IsIdempotentElem (e.map fun r => I (f r)) := Matrix.ext fun i j => by
    refine (hI (fun k => f (e i k)) fun k => f (e k j)).trans (congrArg I ?_)
    simp only [← map_mul, ← map_sum]
    exact congrArg f (congrFun (congrFun he i) j)
  have h₂ : IsIdempotentElem ((1 : Matrix (Fin 1) (Fin 1) ℂ).map fun r => I (smulHom p hp r)) :=
    Matrix.ext fun i j => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      simpa [Matrix.mul_apply] using (map_mul I p p).symm.trans (congrArg I hp)
  refine Subtype.ext ((coe_ofUnital_idemClass f _ he _ h₁ (intertwines_one_one hu _)).trans
    (Eq.trans ?_ (coe_ofUnital_idemClass (smulHom p hp) _ IsIdempotentElem.one _ h₂
      (intertwines_one_one hu _)).symm))
  refine idemClass_congr _ _ _ _ _ _ ⟨Matrix.of fun _ j => I (X j), Matrix.of fun j _ => I (Y j),
    Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, intertwines_one_one hu _,
    intertwines_one_one hu _⟩
  · simp [Matrix.mul_apply, ← map_mul, hYX]
    rfl
  · obtain rfl := Subsingleton.elim i j
    refine (hI X Y).trans ((congrArg I hXY).trans ?_)
    simp
    rfl

/-- **The classes of rank zero over an algebra with a unit** come from the classes over it. -/
theorem ofUnital_map_lift {G R : Type*} [Group G] [TopologicalSpace G] [NormedRing R]
    [NormedAlgebra ℂ R] (x : (trivialAction G R).k0)
    (h : ∀ g r, Unitization.lift (NonUnitalAlgHom.id ℂ R) ((trivialAction G R).unitAction g r) =
      (1 : G →* (R →ₐ[ℂ] R)) g (Unitization.lift (NonUnitalAlgHom.id ℂ R) r)) :
    ofUnital (NonUnitalAlgHom.id ℂ R) (apply_trivialAction _)
      (equivariantK0.map (Unitization.lift (NonUnitalAlgHom.id ℂ R)) h x.1) = x := by
  obtain ⟨e, he, he'⟩ := equivariantK0.exists_addEquiv_ker
    (Unitization.lift (NonUnitalAlgHom.id ℂ R)) h (Unitization.inrNonUnitalAlgHom ℂ R)
    (fun g r => inr_unitAction (α := trivialAction G R) (NonUnitalAlgHom.id ℂ R)
      (apply_trivialAction _) g r)
    (Unitization.fstHom ℂ R) (trivialAction G R).fstHom_unitAction
    (fun a => by simp [Unitization.lift_apply]) (fun a => by simp)
    (fun r => by
      ext
      · simp [sub_eq_add_neg]
      · simp [Unitization.lift_apply, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg])
  refine Subtype.ext ?_
  have h₁ := he (e.symm ⟨x.1, x.2⟩)
  rw [e.apply_symm_apply, he'] at h₁
  exact h₁.symm

/-- The image of a class under an equivariant map to an algebra with a unit. -/
theorem k0Map_eq_ofUnital {G R A : Type*} [Group G] [TopologicalSpace G] [NormedRing R]
    [NormedAlgebra ℂ R] [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {α : AlgAction G A} {j : A →ₙₐ[ℂ] R}
    (hj : α.IsEquivariant (trivialAction G R) j) (f : Unitization ℂ A →ₐ[ℂ] R)
    (hf : ∀ g r, f (α.unitAction g r) = (1 : G →* (R →ₐ[ℂ] R)) g (f r))
    (h : ∀ r, f r = algebraMap ℂ R r.fst + j r.snd) (x : α.k0) :
    k0Map j hj x = ofUnital (NonUnitalAlgHom.id ℂ R) (apply_trivialAction _)
      (equivariantK0.map f hf x.1) := by
  have hl : ∀ (g : G) r, Unitization.lift (NonUnitalAlgHom.id ℂ R)
      ((trivialAction G R).unitAction g r) =
        (1 : G →* (R →ₐ[ℂ] R)) g (Unitization.lift (NonUnitalAlgHom.id ℂ R) r) := fun g r => by
    simp [Unitization.lift_apply, unitAction_apply, trivialAction]
  refine (ofUnital_map_lift (k0Map j hj x) hl).symm.trans (congrArg _ ?_)
  refine k0_map_map_eq _ _ _ _ f hf (fun r => ?_) _
  rw [h]
  simp [Unitization.lift_apply]

end KTheory.AlgAction

end
