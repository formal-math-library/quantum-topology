import Canon.Bridge.Proofs.FactorizationHomology.Representations.Equivalence
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantFree
import Canon.Published3.CharacterStack.EquivariantModule

/-!
# Equivariant modules over the functions on homomorphisms

Let `G = Spec H` be an affine group scheme over a field and `Γ` a group.  `G` acts by conjugation on
the scheme of homomorphisms `Γ → G`, whose ring of functions is `Canon.HomAlgebra k H Γ`.  The
equivariant modules of the proofs are representations of the group functor of `G` on which this ring
acts.  The official ones are comodules over `H` with an action of the ring.

## Main results

* `Published3.Links.EquivariantModules.equivalence`: the two categories are equivalent.
* `Published3.Links.EquivariantModules.equivalence_forget`: the equivalence keeps the underlying
  representations.
-/

noncomputable section

namespace Published3.Links.EquivariantModules

open CategoryTheory TensorProduct FactorizationHomology.Bridge

universe u

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (Γ : Type u) [Group Γ]

/-- The functions on the homomorphisms of `Γ` into `Spec H`, with the coaction of conjugation. -/
def conjugation : RightComodule k H (Canon.HomAlgebra k H Γ) where
  coact := repCoact (Canon.HomAlgebra.conjRep k H Γ)
  coassoc := repCoact_coassoc (Canon.HomAlgebra.conjRep k H Γ)
  coact_counit := LinearMap.ext fun a =>
    (congrArg (TensorProduct.rid k _)
      (LinearMap.congr_fun (repCoact_counit (Canon.HomAlgebra.conjRep k H Γ)) a)).trans (by simp)

variable {k H Γ}

theorem conjugation_coact (a : Canon.HomAlgebra k H Γ) : (conjugation k H Γ).coact a =
    TensorProduct.comm k H _ (Canon.HomAlgebra.conjMap (idPoint k H) a) :=
  congrArg (TensorProduct.comm k H _)
    ((Canon.HomAlgebra.conjActionMap_tmul (idPoint k H) 1 a).trans (one_smul H _))

/-- The action over the ring `H` of a module over an algebra, with the factors exchanged. -/
theorem comm_baseChangeAction {A V : Type u} [CommRing A] [Algebra k A] [AddCommGroup V]
    [Module k V] [Module A V] [IsScalarTower k A V] {μ : A →ₐ[k] Module.End k V}
    (hμ : ∀ a v, μ a v = a • v) (z : H ⊗[k] A) (w : H ⊗[k] V) :
    TensorProduct.comm k H V (Canon.baseChangeAction μ (CommAlgCat.of k H) z w) =
      RightComodule.tensorAct H V (TensorProduct.comm k H A z) (TensorProduct.comm k H V w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul h a =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul g v =>
      change TensorProduct.comm k H V (h • (μ a).baseChange H (g ⊗ₜ v)) = _
      simp [hμ, smul_tmul']

/-- The action over an algebra commutes with the change of the algebra. -/
theorem rTensor_baseChangeAction {A V : Type u} [CommRing A] [Algebra k A] [AddCommGroup V]
    [Module k V] (μ : A →ₐ[k] Module.End k V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) (z : R ⊗[k] A)
    (w : R ⊗[k] V) : f.hom.toLinearMap.rTensor V (Canon.baseChangeAction μ R z w) =
      Canon.baseChangeAction μ S (Algebra.TensorProduct.map f.hom (AlgHom.id k A) z)
        (f.hom.toLinearMap.rTensor V w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r a =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s v => simp [smul_tmul']

/-- The functions act on an equivariant module of the proofs. -/
instance module (W : Canon.EquivariantModule k H Γ) :
    Module (Canon.HomAlgebra k H Γ) W.rep.module :=
  Module.compHom W.rep.module W.smul.toRingHom

instance isScalarTower (W : Canon.EquivariantModule k H Γ) :
    IsScalarTower k (Canon.HomAlgebra k H Γ) W.rep.module :=
  ⟨fun c a v => LinearMap.congr_fun (map_smul W.smul c a) v⟩

/-- An equivariant module of the proofs as an official one. -/
def toOfficial (W : Canon.EquivariantModule k H Γ) : EquivariantModule (conjugation k H Γ) where
  comod := (repToComod k H).obj W.rep
  module := module W
  tower := isScalarTower W
  coact_smul a v := by
    rw [conjugation_coact]
    refine (congrArg (TensorProduct.comm k H _)
      (W.equivariant (CommAlgCat.of k H) (idPoint k H) a v)).trans ?_
    exact comm_baseChangeAction (fun _ _ => rfl) _ _

variable (k H Γ) in
/-- The equivariant modules of the proofs as official ones. -/
def functor : Canon.EquivariantModule k H Γ ⥤ EquivariantModule (conjugation k H Γ) where
  obj := toOfficial
  map {V W} f :=
    { toLinearMap :=
        { toFun := f.hom.hom
          map_add' := map_add f.hom.hom
          map_smul' := f.map_smul }
      comm := ((repToComod k H).map f.hom).2 }

variable (k H Γ) in
/-- An official equivariant module as one of the proofs. -/
def inverse : EquivariantModule (conjugation k H Γ) ⥤ Canon.EquivariantModule k H Γ where
  obj M :=
    { rep := (comodToRep k H).obj M.comod
      smul := Algebra.lsmul k k M.comod.carrier
      equivariant := fun R g a v => by
        have h (w : M.comod.carrier) : ((comodToRep k H).obj M.comod).action R g (1 ⊗ₜ w) =
            g.ofConv.toLinearMap.rTensor M.comod.carrier
              (TensorProduct.comm k _ H (M.comod.coact w)) :=
          (action_one_tmul_eq ((comodToRep k H).obj M.comod) R g w).trans
            (congrArg _ (coaction_comodToRep k H M.comod w))
        have hg := Canon.HomAlgebra.map_conjMap (CommAlgCat.ofHom g.ofConv) (idPoint k H) a
        change M.comod.carrier at v
        refine (h (a • v)).trans ?_
        have h₂ := comm_baseChangeAction (μ := Algebra.lsmul k k M.comod.carrier)
          (fun _ _ => rfl) (Canon.HomAlgebra.conjMap (idPoint k H) a)
          (TensorProduct.comm k _ H (M.comod.coact v))
        rw [TensorProduct.comm_comm] at h₂
        rw [M.coact_smul, conjugation_coact, ← h₂, TensorProduct.comm_comm]
        refine (rTensor_baseChangeAction _ (CommAlgCat.ofHom g.ofConv) _ _).trans ?_
        rw [hg]
        exact congrArg (Canon.baseChangeAction _ R (Canon.HomAlgebra.conjMap g a)) (h v).symm }
  map f := ⟨(comodToRep k H).map (RightComodule.EquivariantModule.Hom.toComod f),
    f.toLinearMap.map_smul⟩

/-- An equivariant module of the proofs comes from the official one. -/
def unitIso (W : Canon.EquivariantModule k H Γ) : W ≅ (inverse k H Γ).obj ((functor k H Γ).obj W) :=
  Canon.EquivariantModule.isoMk ((comodRepEquivalence k H).counitIso.app W.rep).symm fun _ _ => rfl

/-- An official equivariant module comes from the one of the proofs. -/
def counitIso (M : EquivariantModule (conjugation k H Γ)) :
    (functor k H Γ).obj ((inverse k H Γ).obj M) ≅ M where
  hom :=
    { toLinearMap :=
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := LinearMap.ext fun v => (repCoact_comodToRep k H M.comod v).symm.trans
        (rTensor_id_eq k H M.comod.carrier (repCoact ((comodToRep k H).obj M.comod) v)).symm }
  inv :=
    { toLinearMap :=
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := LinearMap.ext fun v => (repCoact_comodToRep k H M.comod v).trans
        (rTensor_id_eq k H M.comod.carrier (M.comod.coact v)).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (k H Γ) in
/-- **Equivariant modules.**  The category of the proofs is the official one, for the functions on
the homomorphisms of `Γ` into `Spec H` with the coaction of conjugation. -/
def equivalence : Canon.EquivariantModule k H Γ ≌ EquivariantModule (conjugation k H Γ) :=
  CategoryTheory.Equivalence.mk (functor k H Γ) (inverse k H Γ)
    (NatIso.ofComponents unitIso fun _ => rfl) (NatIso.ofComponents counitIso fun _ => rfl)

/-- The equivalence keeps the underlying representation. -/
theorem equivalence_forget : (equivalence k H Γ).functor ⋙ EquivariantModule.forget _ =
    Canon.EquivariantModule.forget k H Γ ⋙ (comodRepEquivalence k H).inverse :=
  rfl

/-- The equivalence keeps the action of the functions. -/
theorem equivalence_smul (W : Canon.EquivariantModule k H Γ) (a : Canon.HomAlgebra k H Γ)
    (v : ((equivalence k H Γ).functor.obj W).comod.carrier) : a • v = W.smul a v :=
  rfl

end Published3.Links.EquivariantModules
