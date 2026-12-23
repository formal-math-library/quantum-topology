/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.ActionMatrices
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Equivariant `K_0` is the Grothendieck group of projective modules with an action

Let a compact group `G` act continuously on a complex Banach algebra `R` with unit. The group
`K_0^G(R)` is usually defined as the Grothendieck group of the finitely generated projective modules
over `R` with a compatible continuous action of `G`. In `KTheory.equivariantK0` it is given by
idempotent matrices over `R` that are fixed by `G`, acting through a representation on `ℂ^n`. Here
the two are shown to agree. The image of such a matrix is a module with an action, equivalent
matrices have isomorphic images, and every module with an action is such an image.

## Main definitions

* `KTheory.ProjectiveAction α`: finitely generated projective modules with an action.
* `KTheory.EquivariantIdempotent.image`: the image of an equivariant idempotent.

## Main results

* `KTheory.EquivariantIdempotent.isIsomorphic_image_iff`: equivalent idempotents are those with
  isomorphic images.
* `KTheory.ProjectiveAction.exists_isIsomorphic_image`: every module with an action is an image.
* `KTheory.equivariantK0.exists_isGrothendieckClass`: the Grothendieck group.
-/

open Matrix MulOpposite

noncomputable section

universe u v w

namespace KTheory

variable {G : Type u} [Group G] [TopologicalSpace G] {R : Type v} [NormedRing R] [NormedAlgebra ℂ R]

/-- A **projective module with an action** of the group `G`, over a complex normed algebra `R` on
which `G` acts by the algebra maps `α g`: a finitely generated projective right module with an
action of `G` such that `g (m r) = (g m) α_g(r)`. The action is continuous: the coordinates of
`g m` depend continuously on `g`. -/
structure ProjectiveAction (α : G →* (R →ₐ[ℂ] R)) where
  /-- The elements of the module. -/
  Carrier : Type v
  [addCommGroup : AddCommGroup Carrier]
  [module : Module Rᵐᵒᵖ Carrier]
  [finite : Module.Finite Rᵐᵒᵖ Carrier]
  [projective : Module.Projective Rᵐᵒᵖ Carrier]
  /-- The action of the group. -/
  act : G → Carrier →+ Carrier
  /-- The unit of the group acts as the identity. -/
  act_one : ∀ m, act 1 m = m
  /-- The action is multiplicative. -/
  act_mul : ∀ g h m, act (g * h) m = act g (act h m)
  /-- The action is compatible with that on the algebra: `g (m r) = (g m) α_g(r)`. -/
  act_smul : ∀ g r m, act g (op r • m) = op (α g r) • act g m
  /-- The coordinates of `g m` depend continuously on `g`. -/
  continuous_act : ∀ (φ : Carrier →ₗ[Rᵐᵒᵖ] R) (m : Carrier), Continuous fun g => φ (act g m)

namespace ProjectiveAction

variable {α : G →* (R →ₐ[ℂ] R)}

instance (X : ProjectiveAction α) : AddCommGroup X.Carrier := X.addCommGroup
instance (X : ProjectiveAction α) : Module Rᵐᵒᵖ X.Carrier := X.module
instance (X : ProjectiveAction α) : Module.Finite Rᵐᵒᵖ X.Carrier := X.finite
instance (X : ProjectiveAction α) : Module.Projective Rᵐᵒᵖ X.Carrier := X.projective

/-- Two modules are isomorphic if a linear bijection between them commutes with the actions. -/
def IsIsomorphic (X Y : ProjectiveAction α) : Prop :=
  ∃ f : X.Carrier ≃ₗ[Rᵐᵒᵖ] Y.Carrier, ∀ g m, f (X.act g m) = Y.act g (f m)

/-- The direct sum of two modules. -/
def prod (X Y : ProjectiveAction α) : ProjectiveAction α where
  Carrier := X.Carrier × Y.Carrier
  act g := (X.act g).prodMap (Y.act g)
  act_one m := Prod.ext (X.act_one m.1) (Y.act_one m.2)
  act_mul g h m := Prod.ext (X.act_mul g h m.1) (Y.act_mul g h m.2)
  act_smul g r m := Prod.ext (X.act_smul g r m.1) (Y.act_smul g r m.2)
  continuous_act φ m := by
    have h := (X.continuous_act (φ ∘ₗ LinearMap.inl _ _ _) m.1).add
      (Y.continuous_act (φ ∘ₗ LinearMap.inr _ _ _) m.2)
    refine h.congr fun g => (map_add φ _ _).symm.trans (congrArg φ ?_)
    simp [AddMonoidHom.prodMap]

end ProjectiveAction

/-- The map of columns given by a matrix over a ring, which commutes with multiplication from the
right. -/
def columnMap {p q : ℕ} (M : Matrix (Fin p) (Fin q) R) : (Fin q → R) →ₗ[Rᵐᵒᵖ] (Fin p → R) where
  toFun v := M *ᵥ v
  map_add' := mulVec_add M
  map_smul' r v := mulVec_smul M r v

omit [NormedAlgebra ℂ R] in
/-- A column is a combination of the unit columns. -/
theorem sum_op_smul_single {n : ℕ} (v : Fin n → R) :
    ∑ j, op (v j) • (Pi.single j 1 : Fin n → R) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Algebra maps fix the unit columns. -/
theorem map_single_one (f : R →ₐ[ℂ] R) {n : ℕ} (j : Fin n) :
    (fun i => f ((Pi.single j 1 : Fin n → R) i)) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The value of an algebra map at the product of a matrix and a column. -/
theorem map_mulVec_eq (f : R →ₐ[ℂ] R) {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    (fun j => f ((M *ᵥ v) j)) = M.map f *ᵥ fun j => f (v j) :=
  funext fun i => RingHom.map_mulVec (f : R →+* R) M v i

omit [NormedAlgebra ℂ R] in
/-- A map of columns that commutes with multiplication from the right is given by a matrix. -/
theorem exists_columnMap_eq {p q : ℕ} (φ : (Fin q → R) →ₗ[Rᵐᵒᵖ] (Fin p → R)) :
    ∃ M, columnMap M = φ := by
  refine ⟨of fun i j => φ (Pi.single j 1) i, LinearMap.ext fun v => funext fun i => ?_⟩
  conv_rhs => rw [← sum_op_smul_single v, map_sum, Finset.sum_apply]
  simp [columnMap, mulVec, dotProduct]

namespace EquivariantIdempotent

variable {α : G →* (R →ₐ[ℂ] R)} (P : EquivariantIdempotent α)

/-- The action of the group on columns that belongs to an equivariant idempotent. -/
def operate (g : G) : (Fin P.rank → R) →+ (Fin P.rank → R) :=
  AddMonoidHom.mk' (fun v => (P.rep g).map (algebraMap ℂ R) *ᵥ fun j => α g (v j)) fun v w => by
    rw [← mulVec_add]
    exact congrArg _ (funext fun j => map_add (α g) _ _)

/-- The values of the action on columns. -/
theorem operate_apply (g : G) (v : Fin P.rank → R) :
    P.operate g v = (P.rep g).map (algebraMap ℂ R) *ᵥ fun j => α g (v j) := rfl

/-- The unit of the group fixes the columns. -/
theorem operate_one (v : Fin P.rank → R) : P.operate 1 v = v := by
  simp [operate_apply]

/-- The action on columns is multiplicative. -/
theorem operate_mul (g h : G) (v : Fin P.rank → R) :
    P.operate (g * h) v = P.operate g (P.operate h v) := by
  have hc : (fun j => α g (((P.rep h).map (algebraMap ℂ R) *ᵥ fun j => α h (v j)) j)) =
      (P.rep h).map (algebraMap ℂ R) *ᵥ fun j => α (g * h) (v j) := funext fun i => by
    simp [mulVec, dotProduct, map_mul]
  rw [operate_apply, operate_apply, operate_apply, hc, mulVec_mulVec, ← Matrix.map_mul, ← map_mul]

/-- The action on columns is compatible with that on the algebra. -/
theorem operate_smul (g : G) (r : R) (v : Fin P.rank → R) :
    P.operate g (op r • v) = op (α g r) • P.operate g v := by
  rw [operate_apply, operate_apply, ← mulVec_smul]
  exact congrArg _ (funext fun j => map_mul (α g) _ _)

/-- The action on columns is continuous. -/
theorem continuous_operate (hα : ∀ r, Continuous fun g => α g r) (v : Fin P.rank → R) :
    Continuous fun g => P.operate g v :=
  Continuous.matrix_mulVec (P.continuous_rep.matrix_map (algebraMapCLM ℂ R).continuous)
    (continuous_pi fun j => hα (v j))

/-- The action on the product of a matrix and a column. -/
theorem operate_mulVec {n : ℕ} (g : G) (u : Matrix (Fin P.rank) (Fin n) R) (v : Fin n → R) :
    P.operate g (u *ᵥ v) =
      ((P.rep g).map (algebraMap ℂ R) * u.map (α g)) *ᵥ fun j => α g (v j) := by
  rw [operate_apply, map_mulVec_eq, mulVec_mulVec]

/-- The idempotent commutes with the action on columns. -/
theorem mulVec_operate (g : G) (v : Fin P.rank → R) :
    P.matrix *ᵥ P.operate g v = P.operate g (P.matrix *ᵥ v) := by
  rw [operate_mulVec, operate_apply, mulVec_mulVec, P.equivariant]

/-- A column lies in the image of an idempotent matrix if the matrix fixes it. -/
theorem mem_range_columnMap {v : Fin P.rank → R} :
    v ∈ LinearMap.range (columnMap P.matrix) ↔ P.matrix *ᵥ v = v := by
  refine ⟨?_, fun h => ⟨v, h⟩⟩
  rintro ⟨w, rfl⟩
  exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ w) P.isIdempotentElem)

/-- The **image** of an equivariant idempotent over an algebra with a continuous action. -/
def image (hα : ∀ r, Continuous fun g => α g r) : ProjectiveAction α where
  Carrier := LinearMap.range (columnMap P.matrix)
  finite :=
    have := Module.Finite.equiv (opLinearEquiv Rᵐᵒᵖ (M := R)).symm
    inferInstance
  projective :=
    have := Module.Free.of_equiv (opLinearEquiv Rᵐᵒᵖ (M := R)).symm
    .of_split (Submodule.subtype _) (columnMap P.matrix).rangeRestrict
      (LinearMap.ext fun v => Subtype.ext (P.mem_range_columnMap.1 v.2))
  act g := ((P.operate g).comp (Submodule.subtype _).toAddMonoidHom).codRestrict
    (LinearMap.range (columnMap P.matrix)) fun v => P.mem_range_columnMap.2 (by
      rw [AddMonoidHom.comp_apply, mulVec_operate]
      exact congrArg _ (P.mem_range_columnMap.1 v.2))
  act_one m := Subtype.ext (P.operate_one m)
  act_mul g h m := Subtype.ext (P.operate_mul g h m)
  act_smul g r m := Subtype.ext (P.operate_smul g r m)
  continuous_act φ m := by
    let ψ := φ ∘ₗ (columnMap P.matrix).rangeRestrict
    refine ((IsModuleTopology.continuous_of_linearMap ψ).comp
      (P.continuous_operate hα m.1)).congr fun g => congrArg φ (Subtype.ext ?_)
    exact (P.mulVec_operate g m.1).trans (congrArg _ (P.mem_range_columnMap.1 m.2))

variable {P} in
/-- A module is isomorphic to the image of an idempotent if it embeds onto it. -/
theorem isIsomorphic_image_of_injective (hα : ∀ r, Continuous fun g => α g r)
    {X : ProjectiveAction α} {i : X.Carrier →ₗ[Rᵐᵒᵖ] (Fin P.rank → R)} (hi : Function.Injective i)
    (hr : ∀ v, (∃ m, i m = v) ↔ P.matrix *ᵥ v = v)
    (hg : ∀ g m, i (X.act g m) = P.operate g (i m)) : X.IsIsomorphic (P.image hα) := by
  have h : LinearMap.range i = LinearMap.range (columnMap P.matrix) :=
    Submodule.ext fun v => (hr v).trans P.mem_range_columnMap.symm
  exact ⟨(LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ h),
    fun g m => Subtype.ext (hg g m)⟩

variable {P} in
/-- An equivariant map between images is given by an intertwining matrix. -/
theorem exists_matrix_of_linearMap {Q : EquivariantIdempotent α}
    (f : LinearMap.range (columnMap P.matrix) →ₗ[Rᵐᵒᵖ] LinearMap.range (columnMap Q.matrix))
    (hf : ∀ g m m', m'.1 = P.operate g m.1 → (f m').1 = Q.operate g (f m).1) :
    ∃ u : Matrix (Fin Q.rank) (Fin P.rank) R,
      (∀ x, u *ᵥ x = (f ((columnMap P.matrix).rangeRestrict x)).1) ∧
        ∀ g, (Q.rep g).map (algebraMap ℂ R) * u.map (α g) =
          u * (P.rep g).map (algebraMap ℂ R) := by
  obtain ⟨u, hu⟩ := exists_columnMap_eq
    ((Submodule.subtype _) ∘ₗ f ∘ₗ (columnMap P.matrix).rangeRestrict)
  have hu' : ∀ x, u *ᵥ x = (f ((columnMap P.matrix).rangeRestrict x)).1 := fun x =>
    LinearMap.congr_fun hu x
  refine ⟨u, hu', fun g => Matrix.ext_of_mulVec_single fun j => ?_⟩
  have h := Q.operate_mulVec g u (Pi.single j 1)
  rw [map_single_one, hu'] at h
  rw [← h, ← hf g ((columnMap P.matrix).rangeRestrict (Pi.single j 1))
    ((columnMap P.matrix).rangeRestrict (P.operate g (Pi.single j 1))) (P.mulVec_operate g _),
    ← hu', operate_apply, map_single_one, mulVec_mulVec]

variable {P} in
/-- The images of two equivariant idempotents are isomorphic exactly if they are equivalent. -/
theorem isIsomorphic_image_iff (hα : ∀ r, Continuous fun g => α g r)
    {Q : EquivariantIdempotent α} :
    (P.image hα).IsIsomorphic (Q.image hα) ↔ P.Equivalent Q := by
  constructor
  · rintro ⟨f, hf⟩
    have hfix : ∀ {P : EquivariantIdempotent α} (m : LinearMap.range (columnMap P.matrix)),
        (columnMap P.matrix).rangeRestrict m.1 = m := fun {P} m =>
      Subtype.ext (P.mem_range_columnMap.1 m.2)
    have hf' : ∀ g m, f.symm ((Q.image hα).act g m) = (P.image hα).act g (f.symm m) :=
      fun g m => f.injective (by simp [hf])
    obtain ⟨u, hu, hug⟩ := exists_matrix_of_linearMap (P := P) (Q := Q) f.toLinearMap
      fun g m m' h => by
        obtain rfl : m' = (P.image hα).act g m := Subtype.ext h
        exact congrArg Subtype.val (hf g m)
    obtain ⟨v, hv, hvg⟩ := exists_matrix_of_linearMap (P := Q) (Q := P) f.symm.toLinearMap
      fun g m m' h => by
        obtain rfl : m' = (Q.image hα).act g m := Subtype.ext h
        exact congrArg Subtype.val (hf' g m)
    refine ⟨u, v, Matrix.ext_of_mulVec_single fun j => ?_, Matrix.ext_of_mulVec_single fun j => ?_,
      hug, hvg⟩
    · rw [← mulVec_mulVec, hv, hu, hfix]
      exact congrArg Subtype.val (f.symm_apply_apply _)
    · rw [← mulVec_mulVec, hu, hv, hfix]
      exact congrArg Subtype.val (f.apply_symm_apply _)
  · rintro ⟨u, v, hvu, huv, hu, -⟩
    have hP : ∀ m : LinearMap.range (columnMap P.matrix), v *ᵥ (u *ᵥ m.1) = m.1 := fun m => by
      rw [mulVec_mulVec, hvu]
      exact P.mem_range_columnMap.1 m.2
    refine isIsomorphic_image_of_injective hα (i := columnMap u ∘ₗ Submodule.subtype _)
      (fun m m' h => Subtype.ext ?_) (fun w => ⟨?_, fun h => ?_⟩) fun g m => ?_
    · exact (hP m).symm.trans ((congrArg (v *ᵥ ·) h).trans (hP m'))
    · rintro ⟨m, rfl⟩
      rw [← huv, ← mulVec_mulVec]
      exact congrArg (u *ᵥ ·) (hP m)
    · refine ⟨⟨v *ᵥ w, P.mem_range_columnMap.2 ?_⟩, ?_⟩
      · rw [← hvu, mulVec_mulVec, Matrix.mul_assoc, huv, ← mulVec_mulVec, h]
      · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ w) huv).trans h)
    · refine Eq.trans ?_ (Q.operate_mulVec g u m.1).symm
      rw [hu, ← mulVec_mulVec]
      rfl

end EquivariantIdempotent

namespace ProjectiveAction

variable {α : G →* (R →ₐ[ℂ] R)} {X Y Z X' Y' : ProjectiveAction α}

/-- Isomorphism of modules with an action is symmetric. -/
theorem IsIsomorphic.symm (h : X.IsIsomorphic Y) : Y.IsIsomorphic X := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun g m => f.injective (by simp [hf])⟩

/-- Isomorphism of modules with an action is transitive. -/
theorem IsIsomorphic.trans (h : X.IsIsomorphic Y) (h' : Y.IsIsomorphic Z) : X.IsIsomorphic Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  exact ⟨f.trans f', fun g m => by simp [hf, hf']⟩

/-- Direct sums of isomorphic modules are isomorphic. -/
theorem IsIsomorphic.prod (h : X.IsIsomorphic X') (h' : Y.IsIsomorphic Y') :
    (X.prod Y).IsIsomorphic (X'.prod Y') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  exact ⟨f.prodCongr f', fun g m => Prod.ext (hf g m.1) (hf' g m.2)⟩

omit [NormedAlgebra ℂ R] in
/-- A block diagonal matrix acts on the two parts of a column. -/
theorem reindex_fromBlocks_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (D : Matrix (Fin n) (Fin n) R) (x : Fin m → R) (y : Fin n → R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D) *ᵥ
      (Sum.elim x y ∘ finSumFinEquiv.symm) =
        Sum.elim (A *ᵥ x) (D *ᵥ y) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  simp [Function.comp_assoc]

/-- The image of a direct sum of idempotents is the direct sum of the images. -/
theorem isIsomorphic_image_sum (hα : ∀ r, Continuous fun g => α g r)
    (P Q : EquivariantIdempotent α) :
    ((P.image hα).prod (Q.image hα)).IsIsomorphic ((P.sum Q).image hα) := by
  have hinj : ∀ {x x' : Fin P.rank → R} {y y' : Fin Q.rank → R},
      Sum.elim x y ∘ finSumFinEquiv.symm = Sum.elim x' y' ∘ finSumFinEquiv.symm →
        x = x' ∧ y = y' := fun h => by
    have h' := finSumFinEquiv.symm.surjective.injective_comp_right h
    exact ⟨funext fun i => congrFun h' (.inl i), funext fun i => congrFun h' (.inr i)⟩
  refine EquivariantIdempotent.isIsomorphic_image_of_injective hα
    (i := LinearMap.funLeft Rᵐᵒᵖ R finSumFinEquiv.symm ∘ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin P.rank) (Fin Q.rank) Rᵐᵒᵖ R).symm.toLinearMap ∘ₗ
        ((Submodule.subtype _).prodMap (Submodule.subtype _)))
    (fun m m' h => Prod.ext (Subtype.ext (hinj h).1) (Subtype.ext (hinj h).2))
    (fun w => ⟨?_, fun h => ?_⟩) fun g m => ?_
  · rintro ⟨m, rfl⟩
    refine (reindex_fromBlocks_mulVec P.matrix Q.matrix m.1.1 m.2.1).trans ?_
    rw [P.mem_range_columnMap.1 m.1.2, Q.mem_range_columnMap.1 m.2.2]
    rfl
  · have hw : w = Sum.elim (fun i => w (finSumFinEquiv (.inl i)))
        (fun i => w (finSumFinEquiv (.inr i))) ∘ finSumFinEquiv.symm := funext fun i => by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp
    rw [hw] at h
    obtain ⟨h1, h2⟩ := hinj ((reindex_fromBlocks_mulVec P.matrix Q.matrix _ _).symm.trans h)
    exact ⟨(⟨_, P.mem_range_columnMap.2 h1⟩, ⟨_, Q.mem_range_columnMap.2 h2⟩), hw.symm⟩
  · have h1 : ((P.sum Q).rep g).map (algebraMap ℂ R) = reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks ((P.rep g).map (algebraMap ℂ R)) 0 0 ((Q.rep g).map (algebraMap ℂ R))) := by
      have h : fromBlocks ((P.rep g).map (algebraMap ℂ R)) 0 0 ((Q.rep g).map (algebraMap ℂ R)) =
          (fromBlocks (P.rep g) 0 0 (Q.rep g)).map (algebraMap ℂ R) := by
        simp [fromBlocks_map]
      rw [h]
      rfl
    have h2 : (fun j => α g ((Sum.elim m.1.1 m.2.1 ∘ finSumFinEquiv.symm) j)) =
        Sum.elim (fun j => α g (m.1.1 j)) (fun j => α g (m.2.1 j)) ∘ finSumFinEquiv.symm :=
      funext fun i => by obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp
    refine Eq.symm ((EquivariantIdempotent.operate_apply _ _ _).trans ?_)
    rw [h1]
    exact (congrArg _ h2).trans (reindex_fromBlocks_mulVec _ _ _ _)

/-- In coordinates an action on a projective module is given by matrices. -/
theorem exists_coordinates (X : ProjectiveAction α) :
    ∃ (n : ℕ) (q : (Fin n → R) →ₗ[Rᵐᵒᵖ] X.Carrier) (s : X.Carrier →ₗ[Rᵐᵒᵖ] (Fin n → R))
      (u : G → Matrix (Fin n) (Fin n) R), (∀ m, q (s m) = m) ∧ Continuous u ∧
        (∀ g h, u (g * h) = u g * (u h).map (α g)) ∧
          ∀ g v, s (X.act g (q v)) = u g *ᵥ fun j => α g (v j) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ X.Carrier
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let E : (Fin n → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → Rᵐᵒᵖ) :=
    LinearEquiv.piCongrRight fun _ => MulOpposite.opLinearEquiv Rᵐᵒᵖ
  let q : (Fin n → R) →ₗ[Rᵐᵒᵖ] X.Carrier := f ∘ₗ E.toLinearMap
  let s' : X.Carrier →ₗ[Rᵐᵒᵖ] (Fin n → R) := E.symm.toLinearMap ∘ₗ s
  have hq : ∀ m, q (s' m) = m := fun m =>
    (congrArg f (E.apply_symm_apply _)).trans (LinearMap.congr_fun hs m)
  let u : G → Matrix (Fin n) (Fin n) R := fun g => of fun i j => s' (X.act g (q (Pi.single j 1))) i
  have hu : ∀ g v, s' (X.act g (q v)) = u g *ᵥ fun j => α g (v j) := fun g v => funext fun i => by
    conv_lhs => rw [← sum_op_smul_single v]
    simp only [map_sum, map_smul, X.act_smul, Finset.sum_apply]
    rfl
  refine ⟨n, q, s', u, hq, ?_, fun g h => Matrix.ext_of_mulVec_single fun j => ?_, hu⟩
  · exact continuous_matrix fun i j => X.continuous_act (LinearMap.proj i ∘ₗ s') _
  · have hj : ∀ g, u g *ᵥ Pi.single j 1 = s' (X.act g (q (Pi.single j 1))) := fun g => by
      rw [hu, map_single_one]
    rw [hj, X.act_mul, ← hq (X.act h _), hu, ← hj, map_mulVec_eq, map_single_one, mulVec_mulVec]

/-- **Every projective module with an action is the image of an equivariant idempotent.** -/
theorem exists_isIsomorphic_image [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace R]
    (hα : Continuous fun q : G × R => α q.1 q.2) (X : ProjectiveAction α) :
    ∃ P : EquivariantIdempotent α,
      X.IsIsomorphic (P.image fun _ => hα.comp (continuous_id.prodMk continuous_const)) := by
  obtain ⟨n, q, s, u, hq, huc, hmul, hu⟩ := X.exists_coordinates
  have h1 : ∀ v, s (q v) = u 1 *ᵥ v := fun v => by
    have h := hu 1 v
    rw [X.act_one, map_one] at h
    exact h
  obtain ⟨P, x, y, hyx, hxy, hx⟩ := exists_equivariantIdempotent_matrix hα huc rfl hmul
  have hsm : ∀ m, y *ᵥ (x *ᵥ s m) = s m := fun m => by
    rw [mulVec_mulVec, hyx, ← h1, hq]
  refine ⟨P, EquivariantIdempotent.isIsomorphic_image_of_injective _ (i := columnMap x ∘ₗ s)
    (fun m m' h => ?_) (fun w => ⟨?_, fun h => ?_⟩) fun g m => ?_⟩
  · rw [← hq m, ← hq m', ← hsm m, ← hsm m']
    exact congrArg (fun v => q (y *ᵥ v)) h
  · rintro ⟨m, rfl⟩
    rw [← hxy, ← mulVec_mulVec]
    exact congrArg (x *ᵥ ·) (hsm m)
  · refine ⟨q (y *ᵥ w), ?_⟩
    have h' : x *ᵥ (y *ᵥ w) = w := by rw [mulVec_mulVec, hxy, h]
    change x *ᵥ s (q (y *ᵥ w)) = w
    rw [h1, ← hyx, ← mulVec_mulVec, h', h']
  · refine Eq.trans ?_ (P.operate_mulVec g x (s m)).symm
    rw [hx, ← mulVec_mulVec, ← hu, hq]
    rfl

end ProjectiveAction

/-- **Equivariant `K_0` is a Grothendieck group.** Let a compact group `G` act continuously on a
complex Banach algebra `R` with unit. Then `K_0^G(R)` is the Grothendieck group of the finitely
generated projective modules with an action of `G`: every module has a class, the image of an
idempotent `e` has the class `[e]`, isomorphic modules have the same class, the class of a direct
sum is the sum of the classes, and a function with these two properties comes from exactly one
homomorphism. -/
theorem equivariantK0.exists_isGrothendieckClass [IsTopologicalGroup G] [CompactSpace G]
    [CompleteSpace R] {α : G →* (R →ₐ[ℂ] R)} (hα : Continuous fun q : G × R => α q.1 q.2) :
    ∃ c : ProjectiveAction α → equivariantK0 α,
      (∀ P : EquivariantIdempotent α,
        c (P.image fun _ => hα.comp (continuous_id.prodMk continuous_const)) = equivariantK0.of P) ∧
      (∀ X Y, X.IsIsomorphic Y → c X = c Y) ∧ (∀ X Y, c (X.prod Y) = c X + c Y) ∧
      ∀ (A : Type w) [AddCommGroup A] (φ : ProjectiveAction α → A),
        (∀ X Y, X.IsIsomorphic Y → φ X = φ Y) → (∀ X Y, φ (X.prod Y) = φ X + φ Y) →
          ∃! Φ : equivariantK0 α →+ A, ∀ X, Φ (c X) = φ X := by
  choose P hP using ProjectiveAction.exists_isIsomorphic_image hα
  have hc : ∀ X (Q : EquivariantIdempotent α), X.IsIsomorphic
      (Q.image fun _ => hα.comp (continuous_id.prodMk continuous_const)) →
        equivariantK0.of (P X) = equivariantK0.of Q := fun X Q h =>
    equivariantK0.of_eq_of_equivalent
      ((EquivariantIdempotent.isIsomorphic_image_iff _).1 ((hP X).symm.trans h))
  have hrefl : ∀ X : ProjectiveAction α, X.IsIsomorphic X := fun X =>
    ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  refine ⟨fun X => equivariantK0.of (P X), fun Q => hc _ Q (hrefl _),
    fun X Y h => hc X (P Y) (h.trans (hP Y)), fun X Y => ?_, fun A _ φ hi hs => ?_⟩
  · rw [← equivariantK0.of_sum]
    exact hc _ _ (((hP X).prod (hP Y)).trans (ProjectiveAction.isIsomorphic_image_sum _ _ _))
  · let F : EquivariantIdempotent α → A := fun Q =>
      φ (Q.image fun _ => hα.comp (continuous_id.prodMk continuous_const))
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : equivariantK0 α →+ A, ∀ Q, Φ (equivariantK0.of Q) = F Q :=
      ⟨equivariantK0.lift F
        (fun Q Q' h => hi _ _ ((EquivariantIdempotent.isIsomorphic_image_iff _).2 h))
        (fun Q Q' => (hi _ _ (ProjectiveAction.isIsomorphic_image_sum _ _ _).symm).trans
          (hs _ _)), equivariantK0.lift_of _ _ _⟩
    refine ⟨Φ, fun X => (hΦ _).trans (hi _ _ (hP X)).symm, fun Ψ hΨ =>
      QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun Q => ?_)⟩
    refine Eq.trans ?_ (hΦ Q).symm
    exact (congrArg Ψ (hc _ Q (hrefl _)).symm).trans (hΨ _)

end KTheory
