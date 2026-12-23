import Canon.Lemmas.SatakeTheory.Existence.Representations.PowerComodule

/-!
# Comodules over the functions on a power as representations of the power

A comodule over the functions `K` of a group with the points of `Gⁿ` is a comodule over the
functions on `G` in `n` ways, one for each inclusion of a factor.  The coactions commute, since the
factors do, so they form a representation of the power, with the same actions of all points.

## Main definitions and results

* `LanglandsTheory.PowerGroup.single`: the inclusion of a factor;
* `LanglandsTheory.PowerGroup.ofPowerComodule`: a comodule as a representation of the power.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement HopfAlgebra SatakeTheory
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.PowerGroup

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] {n : ℕ}

variable (k H) in
/-- The inclusion of a factor of the power. -/
def single (i : Fin n) : affineGroupFunctor k H ⟶ powerGroup k H n where
  app R := GrpCat.ofHom (MonoidHom.mulSingle (fun _ : Fin n => Points k H R) i)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun g => funext fun j =>
    (Pi.apply_mulSingle (fun _ => pointsMap k H f.hom) (fun _ => map_one _) i g j).symm)

/-- The points are the products of their factors. -/
theorem prod_single {R : CommAlgCat.{u} k} (g : Fin n → Points k H R) :
    (List.ofFn fun i => (Pi.mulSingle i (g i) : Fin n → Points k H R)).prod = g := by
  funext j
  refine (map_list_prod (Pi.evalMonoidHom (fun _ : Fin n => Points k H R) j) _).trans ?_
  rw [List.map_ofFn, List.ofFn_eq_map]
  have h : ∀ l : List (Fin n), l.Nodup → (l.map (Pi.evalMonoidHom (fun _ => Points k H R) j ∘
      fun i => (Pi.mulSingle i (g i) : Fin n → Points k H R))).prod = if j ∈ l then g j else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, ih hl.2]
      by_cases ha : j = a
      · subst ha
        simp [hl.1]
      · simp [ha]
  simpa using h _ (List.nodup_finRange n)

/-- The exchange of the last two factors of a triple tensor product. -/
theorem lTensor_comm_assoc {W : Type u} [AddCommGroup W] [Module k W] (t : (W ⊗[k] H) ⊗[k] H) :
    (TensorProduct.comm k H H).toLinearMap.lTensor W (TensorProduct.assoc k W H H t) =
      TensorProduct.assoc k W H H (TensorProduct.rightComm k W H H t) := by
  refine LinearMap.congr_fun (f := (TensorProduct.comm k H H).toLinearMap.lTensor W ∘ₗ
    (TensorProduct.assoc k W H H).toLinearMap) (g := (TensorProduct.assoc k W H H).toLinearMap ∘ₗ
      (TensorProduct.rightComm k W H H).toLinearMap) (TensorProduct.ext_threefold fun _ _ _ => ?_) t
  simp

variable (e : powerGroup k H n ⟶ affineGroupFunctor k K) (M : FDComod.{u, u} k K)

/-- The homomorphism of a factor. -/
abbrev factorHom (i : Fin n) : affineGroupFunctor k H ⟶ powerGroup k K 1 :=
  single k H i ≫ e ≫ (oneIso k K).inv

/-- The coactions of the factors commute. -/
theorem powerCoact_commute {i j : Fin n} (hij : i ≠ j) :
    (powerCoact (factorHom e i) (.ofComodule M)).rTensor H ∘ₗ
        powerCoact (factorHom e j) (.ofComodule M) =
      (TensorProduct.rightComm k _ H H).toLinearMap ∘ₗ
        (powerCoact (factorHom e j) (.ofComodule M)).rTensor H ∘ₗ
          powerCoact (factorHom e i) (.ofComodule M) := by
  let V : PowerRepresentation k K 1 := .ofComodule M
  let f₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let f₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  let R := CommAlgCat.of k (H ⊗[k] H)
  have h1 : LinearMap.mul' k (H ⊗[k] H) ∘ₗ TensorProduct.map f₁.toLinearMap f₂.toLinearMap =
      LinearMap.id := TensorProduct.ext' fun a b => by simp [f₁, f₂]
  have h2 : LinearMap.mul' k (H ⊗[k] H) ∘ₗ TensorProduct.map f₂.toLinearMap f₁.toLinearMap =
      (TensorProduct.comm k H H).toLinearMap := TensorProduct.ext' fun a b => by simp [f₁, f₂]
  refine LinearMap.ext fun v => ?_
  have hc : V.action R ((factorHom e i).app R (Points.ofAlgHom k H f₁))
        (V.action R ((factorHom e j).app R (Points.ofAlgHom k H f₂)) (1 ⊗ₜ v)) =
      V.action R ((factorHom e j).app R (Points.ofAlgHom k H f₂))
        (V.action R ((factorHom e i).app R (Points.ofAlgHom k H f₁)) (1 ⊗ₜ v)) := by
    have h := (Pi.mulSingle_commute (f := fun _ : Fin n => Points k H R) hij
      (Points.ofAlgHom k H f₁) (Points.ofAlgHom k H f₂)).map ((e ≫ (oneIso k K).inv).app R).hom
    have h' := congrArg (V.action R) h.eq
    exact LinearMap.congr_fun ((RepresentationAction.action_mul V _ _).symm.trans
      (h'.trans (RepresentationAction.action_mul V _ _))) (1 ⊗ₜ v)
  rw [action_ofAlgHom (factorHom e j) V (R := R) f₂,
    action_lTensor (factorHom e i) V (R := R) f₁ f₂,
    action_ofAlgHom (factorHom e i) V (R := R) f₁,
    action_lTensor (factorHom e j) V (R := R) f₂ f₁, h1, h2] at hc
  refine (TensorProduct.assoc k V.carrier H H).injective
    (((LinearMap.congr_fun (LinearMap.lTensor_id _ _) _).symm.trans
      ((TensorProduct.comm k V.carrier (H ⊗[k] H)).injective hc)).trans ?_)
  exact lTensor_comm_assoc _

/-- **A comodule over the functions on the power is a representation of the power.** -/
def ofPowerComodule : PowerRepresentation k H n where
  carrier := (PowerRepresentation.ofComodule M).carrier
  coact i := powerCoact (factorHom e i) (.ofComodule M)
  coassoc i := (powerComodule (factorHom e i) (.ofComodule M)).coassoc
  counit i := (powerComodule (factorHom e i) (.ofComodule M)).counit
  commute := powerCoact_commute e M

/-- A point of a factor acts as its image in the power. -/
theorem factorAction_ofPowerComodule (R : CommAlgCat.{u} k) (i : Fin n) (g : Points k H R) :
    (ofPowerComodule e M).factorAction R i g =
      (PowerRepresentation.ofComodule M).action R ((factorHom e i).app R g) := by
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  have hg : Points.ofAlgHom k H (pointsEquiv k H R g) = g := (pointsEquiv k H R).left_inv g
  have h := action_ofAlgHom (factorHom e i) (.ofComodule M) (pointsEquiv k H R g) v
  rw [hg] at h
  have hr : r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) := by simp [TensorProduct.smul_tmul']
  rw [RepresentationAction.factorAction_tmul]
  refine Eq.trans ?_ ((congrArg ((PowerRepresentation.ofComodule M).action R _) hr).trans
    (map_smul _ _ _)).symm
  exact congrArg (r • ·) h.symm

/-- The points act as those of the comodule. -/
theorem action_ofPowerComodule (R : CommAlgCat.{u} k) (g : Fin n → Points k H R) :
    (ofPowerComodule e M).action R g =
      (PowerRepresentation.ofComodule M).action R ((e ≫ (oneIso k K).inv).app R g) := by
  let V : PowerRepresentation k K 1 := .ofComodule M
  let A : (powerGroup k K 1).obj R →* Module.End R (R ⊗[k] V.carrier) :=
    { toFun := V.action R
      map_one' := RepresentationAction.action_one V
      map_mul' := RepresentationAction.action_mul V }
  let B : (Fin n → Points k H R) →* Module.End R (R ⊗[k] V.carrier) :=
    A.comp ((e ≫ (oneIso k K).inv).app R).hom
  have h := (map_list_prod B _).symm.trans (congrArg B (prod_single g))
  rw [List.map_ofFn] at h
  refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))) h
  exact factorAction_ofPowerComodule e M R i (g i)

/-- **Every comodule over the functions on the power is a representation of the power**, with the
same actions of all points. -/
theorem exists_powerRepresentation (e : affineGroupFunctor k K ≅ powerGroup k H n)
    (M : FDComod.{u, u} k K) :
    ∃ (V : PowerRepresentation k H n) (φ : M.carrier ≃ₗ[k] V.carrier), ∀ (R : CommAlgCat.{u} k)
      (g : (affineGroupFunctor k K).obj R) (v : M.carrier),
        φ.toLinearMap.lTensor R
            ((PowerRepresentation.ofComodule M).action R (fun _ => g) (1 ⊗ₜ v)) =
          V.action R (e.hom.app R g) (1 ⊗ₜ φ v) := by
  refine ⟨ofPowerComodule e.inv M, LinearEquiv.refl k M.carrier, fun R g v => ?_⟩
  have h : e.inv.app R (e.hom.app R g) = g := ConcreteCategory.congr_hom (e.hom_inv_id_app R) g
  exact (LinearMap.congr_fun (LinearMap.lTensor_id R M.carrier) _).trans
    ((congrArg (fun x : (affineGroupFunctor k K).obj R =>
      (PowerRepresentation.ofComodule M).action R ((oneIso k K).inv.app R x) (1 ⊗ₜ v)) h.symm).trans
        (LinearMap.congr_fun (action_ofPowerComodule e.inv M R (e.hom.app R g)) _).symm)

end LanglandsTheory.PowerGroup

end
