/-
The maps of the canonical mapping cylinders on exterior algebras of cohomology.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.BordismMap

/-!
# Canonical mapping cylinders

The mapping cylinders of the associativity, unit and symmetry diffeomorphisms of disjoint unions
have the maps required of a monoidal functor to super vector spaces, and the bent cylinder is a
perfect pairing.

## Main results

* `FurtherTheory.OddTheory.bordismMap_sumAssoc`, `FurtherTheory.OddTheory.bordismMap_emptySum`,
  `FurtherTheory.OddTheory.bordismMap_sumEmpty`, `FurtherTheory.OddTheory.bordismMap_sumComm`.
* `FurtherTheory.OddTheory.isPerfPair_bendOut`: the pairing of the bent cylinder is perfect.
* `FurtherTheory.OddTheory.exists_involute_eq_neg`: odd vectors.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB Module

noncomputable section

namespace FurtherTheory.OddTheory

section Spaces

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem sumFst_inl_apply (a : TotalHomology X) : sumFst X Y (totalMap (inlMap X Y) a) = a :=
  DFunLike.congr_fun sumFst_inl a

theorem sumFst_inr_apply (b : TotalHomology Y) : sumFst X Y (totalMap (inrMap X Y) b) = 0 :=
  DFunLike.congr_fun sumFst_inr b

theorem sumSnd_inl_apply (a : TotalHomology X) : sumSnd X Y (totalMap (inlMap X Y) a) = 0 :=
  DFunLike.congr_fun sumSnd_inl a

theorem sumSnd_inr_apply (b : TotalHomology Y) : sumSnd X Y (totalMap (inrMap X Y) b) = b :=
  DFunLike.congr_fun sumSnd_inr b

/-- A space without points has no homology. -/
instance [IsEmpty X] : Subsingleton (TotalHomology X) := by
  refine ⟨fun a b => ?_⟩
  have h : inlMap X X = inrMap X X := ContinuousMap.ext fun x => isEmptyElim x
  have e := (bijective_totalMap_sum X X).1 (a₁ := (a, b)) (a₂ := (b, a)) (by
    show totalMap (inlMap X X) a + totalMap (inrMap X X) b =
      totalMap (inlMap X X) b + totalMap (inrMap X X) a
    rw [h, add_comm])
  exact congrArg Prod.fst e

instance [IsEmpty X] : Subsingleton (TotalHomology X →+ ℂ) :=
  ⟨fun φ ψ => AddMonoidHom.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩

/-- A space with points has a nonzero class of degree zero, seen by a homomorphism. -/
theorem exists_hom_totalHomology_ne_zero (X : Type) [TopologicalSpace X] [Nonempty X] :
    ∃ φ : TotalHomology X →+ ℂ, φ ≠ 0 := by
  have : PathConnectedSpace (TopCat.of Unit) := inferInstanceAs (PathConnectedSpace Unit)
  let e : HomologyGroup 0 Unit ≃+ ℤ := ((CategoryTheory.asIso (TopCat.singularHomology₀ε
    (TopCat.of Unit) (ModuleCat.of ℤ (ULift.{0} ℤ)))).toLinearEquiv.trans
      ULift.moduleEquiv).toAddEquiv
  let x : X := Classical.arbitrary X
  let f : C(Unit, X) := .const Unit x
  let g : C(X, Unit) := .const X ()
  let ψ : TotalHomology Unit →+ ℂ :=
    (Int.castAddHom ℂ).comp (e.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ 0))
  refine ⟨ψ.comp (totalMap g), fun h => ?_⟩
  have h₁ := DFunLike.congr_fun h (totalMap f (Pi.single 0 (e.symm 1)))
  have h₂ : (totalMap g) (totalMap f (Pi.single 0 (e.symm 1))) = Pi.single 0 (e.symm 1) := by
    have := DFunLike.congr_fun (totalMap_comp g f) (Pi.single 0 (e.symm 1))
    rw [show g.comp f = .id Unit from rfl, totalMap_id] at this
    exact this.symm
  rw [AddMonoidHom.comp_apply, h₂] at h₁
  simp [ψ] at h₁

/-- A sum with an empty space on the left. -/
theorem pull_sumSnd_of_isEmpty [IsEmpty X] {f : C(X ⊕ Y, Y)} (h : f.comp (inrMap X Y) = .id Y)
    (v : Polyvector (TotalHomology X →+ ℂ)) (y : Polyvector (TotalHomology Y →+ ℂ)) :
    pull (sumFst X Y) v * pull (sumSnd X Y) y = pull (totalMap f) (scalarEquiv _ v • y) := by
  have e : sumSnd X Y = totalMap f := by
    refine sumHomology_hom_ext (AddMonoidHom.ext fun a => ?_) ?_
    · rw [Subsingleton.elim a 0, map_zero, map_zero]
    · rw [sumSnd_inr, ← totalMap_comp, h, totalMap_id]
  obtain ⟨c, rfl⟩ := (scalarEquiv (TotalHomology X →+ ℂ)).symm.surjective v
  have hc : pull (sumFst X Y) ((scalarEquiv (TotalHomology X →+ ℂ)).symm c) = algebraMap ℂ _ c :=
    AlgHom.commutes _ c
  rw [hc, e, LinearEquiv.apply_symm_apply, map_smul, Algebra.smul_def]

/-- A sum with an empty space on the right. -/
theorem pull_sumFst_of_isEmpty [IsEmpty Y] {f : C(X ⊕ Y, X)} (h : f.comp (inlMap X Y) = .id X)
    (x : Polyvector (TotalHomology X →+ ℂ)) (v : Polyvector (TotalHomology Y →+ ℂ)) :
    pull (sumFst X Y) x * pull (sumSnd X Y) v = pull (totalMap f) (scalarEquiv _ v • x) := by
  have e : sumFst X Y = totalMap f := by
    refine sumHomology_hom_ext ?_ (AddMonoidHom.ext fun a => ?_)
    · rw [sumFst_inl, ← totalMap_comp, h, totalMap_id]
    · rw [Subsingleton.elim a 0, map_zero, map_zero]
  obtain ⟨c, rfl⟩ := (scalarEquiv (TotalHomology Y →+ ℂ)).symm.surjective v
  have hc : pull (sumSnd X Y) ((scalarEquiv (TotalHomology Y →+ ℂ)).symm c) = algebraMap ℂ _ c :=
    AlgHom.commutes _ c
  rw [hc, e, LinearEquiv.apply_symm_apply, map_smul, Algebra.smul_def, Algebra.commutes]

/-- The exchange of two spaces. -/
theorem sum_comm {f : C(X ⊕ Y, Y ⊕ X)} (h₁ : f.comp (inlMap X Y) = inrMap Y X)
    (h₂ : f.comp (inrMap X Y) = inlMap Y X) :
    (sumFst Y X).comp (totalMap f) = sumSnd X Y ∧ (sumSnd Y X).comp (totalMap f) = sumFst X Y := by
  constructor
  · refine sumHomology_hom_ext ?_ ?_
    · rw [AddMonoidHom.comp_assoc, ← totalMap_comp, h₁, sumFst_inr, sumSnd_inl]
    · rw [AddMonoidHom.comp_assoc, ← totalMap_comp, h₂, sumFst_inl, sumSnd_inr]
  · refine sumHomology_hom_ext ?_ ?_
    · rw [AddMonoidHom.comp_assoc, ← totalMap_comp, h₁, sumSnd_inr, sumFst_inl]
    · rw [AddMonoidHom.comp_assoc, ← totalMap_comp, h₂, sumSnd_inl, sumFst_inr]

/-- The exchange of polyvectors of two spaces, with the sign rule of Koszul. -/
theorem pull_sum_comm {f : C(X ⊕ Y, Y ⊕ X)} (h₁ : f.comp (inlMap X Y) = inrMap Y X)
    (h₂ : f.comp (inrMap X Y) = inlMap Y X) (a b : ZMod 2) {x : Polyvector (TotalHomology X →+ ℂ)}
    {y : Polyvector (TotalHomology Y →+ ℂ)} (hx : CliffordAlgebra.involute x = (-1 : ℂ) ^ a.val • x)
    (hy : CliffordAlgebra.involute y = (-1 : ℂ) ^ b.val • y) :
    pull (sumFst X Y) x * pull (sumSnd X Y) y = pull (totalMap f)
      ((-1 : ℂ) ^ (a.val * b.val) • (pull (sumFst Y X) y * pull (sumSnd Y X) x)) := by
  obtain ⟨e₁, e₂⟩ := sum_comm h₁ h₂
  rw [map_smul, map_mul, pull_pull, pull_pull, e₁, e₂]
  refine mul_comm_of_parity a b ?_ ?_
  · rw [pull, involute_push, hx, map_smul]
  · rw [pull, involute_push, hy, map_smul]

/-- A correspondence from two copies of a space that is an isomorphism on each copy pairs
polyvectors without kernel. -/
theorem eq_zero_of_corr_sum {W F : Type} [TopologicalSpace W] [TopologicalSpace F] [IsEmpty F]
    [Module.Free ℤ (TotalHomology X)] [Module.Finite ℤ (TotalHomology X)]
    [Module.Free ℤ (TotalHomology (X ⊕ X))] [Module.Finite ℤ (TotalHomology (X ⊕ X))]
    [Module.Finite ℤ (TotalHomology W)] {I : C(X ⊕ X, W)} (O : C(F, W))
    (hI : totalMap (I.comp (inlMap X X)) = totalMap (I.comp (inrMap X X)))
    (hI' : Function.Bijective (totalMap (I.comp (inrMap X X))))
    {x : Polyvector (TotalHomology X →+ ℂ)}
    (h : ∀ y, corr (totalMap I) (totalMap O) (pull (sumFst X X) x * pull (sumSnd X X) y) = 0) :
    x = 0 := by
  let e := AddEquiv.ofBijective _ hI'
  refine eq_zero_of_corr_add (F := TotalHomology F) fun y => ?_
  have key := corr_pull (i := totalMap I) (j := totalMap O)
    (i' := AddMonoidHom.fst (TotalHomology X) (TotalHomology X) + .snd _ _)
    (j' := (0 : TotalHomology F →+ TotalHomology X)) (a := (sumHomology X X).symm.toAddMonoidHom)
    (b := .id _) (c := e.symm.toAddMonoidHom) (sumHomology X X).symm.bijective e.symm.bijective
    (sumHomology_hom_ext (AddMonoidHom.ext fun a => ?_) (AddMonoidHom.ext fun a => ?_))
    (AddMonoidHom.ext fun a => ?_) (pull (.fst _ _) x * pull (.snd _ _) y)
  · rw [pull_id, map_mul (pull _)] at key
    refine key.symm.trans (Eq.trans (congrArg _ (congrArg₂ (· * ·) ?_ ?_)) (h y))
    · exact pull_pull _ _ _
    · exact pull_pull _ _ _
  · have h₁ : totalMap I (totalMap (inlMap X X) a) = e a := by
      have := DFunLike.congr_fun hI a
      rwa [totalMap_comp] at this
    have h₂ := sumHomology_symm_inl (Y := X) a
    simp [h₁, h₂]
  · have h₁ : totalMap I (totalMap (inrMap X X) a) = e a := by
      have : totalMap (I.comp (inrMap X X)) a = e a := rfl
      rwa [totalMap_comp] at this
    have h₂ := sumHomology_symm_inr (X := X) a
    simp [h₁, h₂]
  · rw [Subsingleton.elim a 0, map_zero, map_zero]

section Assoc

variable {f : C((X ⊕ Y) ⊕ Z, X ⊕ (Y ⊕ Z))}
  (h₁ : f.comp ((inlMap (X ⊕ Y) Z).comp (inlMap X Y)) = inlMap X (Y ⊕ Z))
  (h₂ : f.comp ((inlMap (X ⊕ Y) Z).comp (inrMap X Y)) = (inrMap X (Y ⊕ Z)).comp (inlMap Y Z))
  (h₃ : f.comp (inrMap (X ⊕ Y) Z) = (inrMap X (Y ⊕ Z)).comp (inrMap Y Z))

include h₁ h₂ h₃

/-- The parts of a class of a union of three spaces. -/
theorem sum_assoc : (sumFst X (Y ⊕ Z)).comp (totalMap f) = (sumFst X Y).comp (sumFst (X ⊕ Y) Z) ∧
    (sumFst Y Z).comp ((sumSnd X (Y ⊕ Z)).comp (totalMap f)) =
      (sumSnd X Y).comp (sumFst (X ⊕ Y) Z) ∧
    (sumSnd Y Z).comp ((sumSnd X (Y ⊕ Z)).comp (totalMap f)) = sumSnd (X ⊕ Y) Z := by
  have e₁ : ∀ a, totalMap f (totalMap (inlMap (X ⊕ Y) Z) (totalMap (inlMap X Y) a)) =
      totalMap (inlMap X (Y ⊕ Z)) a := fun a => by
    rw [← h₁, totalMap_comp, totalMap_comp]
    rfl
  have e₂ : ∀ b, totalMap f (totalMap (inlMap (X ⊕ Y) Z) (totalMap (inrMap X Y) b)) =
      totalMap (inrMap X (Y ⊕ Z)) (totalMap (inlMap Y Z) b) := fun b => by
    have := DFunLike.congr_fun (congrArg totalMap h₂) b
    rwa [totalMap_comp, totalMap_comp, totalMap_comp] at this
  have e₃ : ∀ c, totalMap f (totalMap (inrMap (X ⊕ Y) Z) c) =
      totalMap (inrMap X (Y ⊕ Z)) (totalMap (inrMap Y Z) c) := fun c => by
    have := DFunLike.congr_fun (congrArg totalMap h₃) c
    rwa [totalMap_comp, totalMap_comp] at this
  refine ⟨?_, ?_, ?_⟩ <;>
    refine sumHomology_hom_ext (sumHomology_hom_ext ?_ ?_) ?_ <;>
    refine AddMonoidHom.ext fun a => ?_ <;>
    simp [e₁, e₂, e₃, sumFst_inl_apply, sumFst_inr_apply, sumSnd_inl_apply, sumSnd_inr_apply]

/-- Products of polyvectors of three spaces. -/
theorem pull_assoc (x : Polyvector (TotalHomology X →+ ℂ)) (y : Polyvector (TotalHomology Y →+ ℂ))
    (z : Polyvector (TotalHomology Z →+ ℂ)) :
    pull (sumFst (X ⊕ Y) Z) (pull (sumFst X Y) x * pull (sumSnd X Y) y) *
        pull (sumSnd (X ⊕ Y) Z) z =
      pull (totalMap f) (pull (sumFst X (Y ⊕ Z)) x * pull (sumSnd X (Y ⊕ Z))
        (pull (sumFst Y Z) y * pull (sumSnd Y Z) z)) := by
  obtain ⟨e₁, e₂, e₃⟩ := sum_assoc h₁ h₂ h₃
  rw [map_mul, map_mul, map_mul, map_mul, pull_pull, pull_pull, pull_pull, pull_pull, pull_pull,
    pull_pull, pull_pull, e₁, ← e₂, ← e₃, mul_assoc]

end Assoc

end Spaces

variable (M N P : ClosedOrientedManifold 2)

/-- The product cylinder goes to the identity. -/
theorem bordismMap_cylinder : bordismMap (cylinder M) = LinearMap.id := by
  have h₁ : totalMap (cylinder M).inEnd = totalMap (cylinder M).outEnd :=
    totalMap_eq_of_homotopic (homotopic_inEnd_outEnd_cylinder M)
  have h₂ : Function.Bijective (totalMap (cylinder M).inEnd) :=
    bijective_totalMap (g := cylinderProj M) (by rw [cylinderProj_comp_inEnd])
      (homotopic_inEnd_comp_cylinderProj M)
  refine LinearMap.ext fun x => ?_
  exact (corr_of_bijective (r := .id _) h₂ h₁ x).trans (pull_id x)

/-- The isomorphisms for disjoint unions are even. -/
theorem involute_sumIso (x : Space M) (y : Space N) :
    CliffordAlgebra.involute (sumIso M N (x ⊗ₜ y)) =
      sumIso M N (CliffordAlgebra.involute x ⊗ₜ CliffordAlgebra.involute y) := by
  rw [sumIso_tmul, sumIso_tmul]
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact involute_push _ _
  · exact involute_push _ _

/-- The associativity isomorphisms. -/
theorem bordismMap_sumAssoc (x : Space M) (y : Space N) (z : Space P) :
    bordismMap ((cylinder (M.sum (N.sum P))).relabelIn (ClosedOrientedManifold.sumAssoc M N P)
      (ClosedOrientedManifold.preserves_sumAssoc M N P))
        (sumIso (M.sum N) P (sumIso M N (x ⊗ₜ y) ⊗ₜ z)) =
      sumIso M (N.sum P) (x ⊗ₜ sumIso N P (y ⊗ₜ z)) := by
  let f : C((M.carrier ⊕ N.carrier) ⊕ P.carrier, M.carrier ⊕ (N.carrier ⊕ P.carrier)) :=
    ⟨ClosedOrientedManifold.sumAssoc M N P, (ClosedOrientedManifold.sumAssoc M N P).continuous⟩
  have e : sumIso (M.sum N) P (sumIso M N (x ⊗ₜ y) ⊗ₜ z) =
      (pull (totalMap f) (sumIso M (N.sum P) (x ⊗ₜ sumIso N P (y ⊗ₜ z))) :) := by
    rw [sumIso_tmul, sumIso_tmul, sumIso_tmul, sumIso_tmul]
    exact pull_assoc rfl rfl rfl x y z
  rw [e]
  exact bordismMap_relabelIn_cylinder _ _ _

/-- The isomorphism for the empty surface. -/
def emptyIso : Space (ClosedOrientedManifold.empty 2) ≃ₗ[ℂ] ℂ :=
  scalarEquiv _

/-- The space of the empty surface is even. -/
theorem involute_empty (v : Space (ClosedOrientedManifold.empty 2)) :
    CliffordAlgebra.involute v = v := by
  obtain ⟨c, rfl⟩ := emptyIso.symm.surjective v
  exact AlgHom.commutes _ c

/-- The left unit isomorphisms. -/
theorem bordismMap_emptySum (v : Space (ClosedOrientedManifold.empty 2)) (x : Space M) :
    bordismMap ((cylinder M).relabelIn (ClosedOrientedManifold.emptySum M)
      (ClosedOrientedManifold.preserves_emptySum M)) (sumIso _ M (v ⊗ₜ x)) = emptyIso v • x := by
  have e : sumIso _ M (v ⊗ₜ x) = (pull (totalMap ⟨ClosedOrientedManifold.emptySum M,
      (ClosedOrientedManifold.emptySum M).continuous⟩) (emptyIso v • x) :) := by
    rw [sumIso_tmul]
    exact pull_sumSnd_of_isEmpty rfl v x
  rw [e]
  exact bordismMap_relabelIn_cylinder _ _ _

/-- The right unit isomorphisms. -/
theorem bordismMap_sumEmpty (x : Space M) (v : Space (ClosedOrientedManifold.empty 2)) :
    bordismMap ((cylinder M).relabelIn (ClosedOrientedManifold.sumEmpty M)
      (ClosedOrientedManifold.preserves_sumEmpty M)) (sumIso M _ (x ⊗ₜ v)) = emptyIso v • x := by
  have e : sumIso M _ (x ⊗ₜ v) = (pull (totalMap ⟨ClosedOrientedManifold.sumEmpty M,
      (ClosedOrientedManifold.sumEmpty M).continuous⟩) (emptyIso v • x) :) := by
    rw [sumIso_tmul]
    exact pull_sumFst_of_isEmpty rfl x v
  rw [e]
  exact bordismMap_relabelIn_cylinder _ _ _

/-- The symmetry isomorphisms, with the sign rule of Koszul. -/
theorem bordismMap_sumComm (a b : ZMod 2) {x : Space M} {y : Space N}
    (hx : CliffordAlgebra.involute x = (-1 : ℂ) ^ a.val • x)
    (hy : CliffordAlgebra.involute y = (-1 : ℂ) ^ b.val • y) :
    bordismMap ((cylinder (N.sum M)).relabelIn (ClosedOrientedManifold.sumComm M N)
      (ClosedOrientedManifold.preserves_sumComm M N)) (sumIso M N (x ⊗ₜ y)) =
        (-1 : ℂ) ^ (a.val * b.val) • sumIso N M (y ⊗ₜ x) := by
  have e : sumIso M N (x ⊗ₜ y) = (pull (totalMap ⟨ClosedOrientedManifold.sumComm M N,
      (ClosedOrientedManifold.sumComm M N).continuous⟩)
        ((-1 : ℂ) ^ (a.val * b.val) • sumIso N M (y ⊗ₜ x)) :) := by
    rw [sumIso_tmul, sumIso_tmul]
    exact pull_sum_comm rfl rfl a b hx hy
  rw [e]
  exact bordismMap_relabelIn_cylinder _ _ _

variable {M N} in
/-- A bordism with points between two surfaces without points has the map zero. -/
theorem bordismMap_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier] (W : BordismB M N)
    [Nonempty W.carrier] : bordismMap W = 0 := by
  obtain ⟨φ, hφ⟩ := exists_hom_totalHomology_ne_zero W.carrier
  exact LinearMap.ext (corr_of_subsingleton hφ _ _)

variable {M} in
/-- The space of a surface with points has odd vectors. -/
theorem exists_involute_eq_neg [Nonempty M.carrier] :
    ∃ x : Space M, x ≠ 0 ∧ CliffordAlgebra.involute x = -x := by
  obtain ⟨φ, hφ⟩ := exists_hom_totalHomology_ne_zero M.carrier
  refine ⟨fstVec φ, fun h => hφ ?_, CliffordAlgebra.involute_ι _⟩
  exact congrArg Prod.fst
    ((ExteriorAlgebra.ι_eq_zero_iff (R := ℂ) (φ, (0 : TotalHomology _ →+ ℂ))).1 h)

/-- The pairing of the bent cylinder has no kernel. -/
theorem eq_zero_of_bendOut {x : Space M.reverse}
    (h : ∀ y : Space M, bordismMap (cylinder M).bendOut (sumIso M.reverse M (x ⊗ₜ y)) = 0) :
    x = 0 := by
  have : Module.Free ℤ (TotalHomology (M.reverse.carrier ⊕ M.reverse.carrier)) :=
    inferInstanceAs (Module.Free ℤ (TotalHomology (M.reverse.sum M).carrier))
  have : Module.Finite ℤ (TotalHomology (M.reverse.carrier ⊕ M.reverse.carrier)) :=
    inferInstanceAs (Module.Finite ℤ (TotalHomology (M.reverse.sum M).carrier))
  refine eq_zero_of_corr_sum (X := M.reverse.carrier) (I := (cylinder M).bendOut.inEnd)
    (cylinder M).bendOut.outEnd ?_ ?_ fun y => ?_
  · exact (totalMap_eq_of_homotopic (homotopic_inEnd_outEnd_cylinder M)).symm
  · exact bijective_totalMap (f := (cylinder M).inEnd) (g := cylinderProj M)
      (by rw [cylinderProj_comp_inEnd]) (homotopic_inEnd_comp_cylinderProj M)
  · exact (congrArg (bordismMap (cylinder M).bendOut)
      (sumIso_tmul (M := M.reverse) (N := M) x y)).symm.trans (h y)

/-- The bent cylinder is a perfect pairing. -/
theorem isPerfPair_bendOut : LinearMap.IsPerfPair (TensorProduct.curry (emptyIso.toLinearMap ∘ₗ
    bordismMap (cylinder M).bendOut ∘ₗ (sumIso M.reverse M).toLinearMap)) := by
  refine LinearMap.IsPerfPair.of_bijective _ ?_
  set p := TensorProduct.curry (emptyIso.toLinearMap ∘ₗ
    bordismMap (cylinder M).bendOut ∘ₗ (sumIso M.reverse M).toLinearMap)
  have hp : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    eq_zero_of_bendOut M fun y => emptyIso.map_eq_zero_iff.1 (LinearMap.congr_fun hx y)
  have h : finrank ℂ (Space M.reverse) = finrank ℂ (Space M →ₗ[ℂ] ℂ) :=
    (Subspace.dual_finrank_eq (K := ℂ) (V := Space M)).symm
  exact ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hp⟩

end FurtherTheory.OddTheory

end
